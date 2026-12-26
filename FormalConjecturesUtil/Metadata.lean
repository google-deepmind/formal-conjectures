/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
module

public import Lean

/-!
# Canonical problem metadata

The website, the Erdős status checker, the proof-link checker, the comparator
workspace generator and the review tooling all need overlapping facts about
this repository's declarations, and each has been re-deriving them. This
module is where the shared representation lives, so that one semantic fact is
interpreted once.

It starts deliberately small: `FormalProofInfo` is the schema
`extract_names` exports as `formalProofs` (`schemaVersion` 2), moved here so
its next consumer imports it rather than restating it. A `ProblemSpec`
bundling declaration, module, category, subjects, question kind and source
range belongs here too, and arrives when `extract_names`' internal
`TheoremInfo` migrates; growing it ahead of its consumers would be schema
fiction.

`openSteps` and `restsOn` are here for the same reason: what a proof rests on is read off the
environment once, by one function, instead of each tool deciding it again.
-/

public section
open Lean

namespace FormalConjectures.Metadata

/-- One formal proof attached to a declaration. Assumptions belong to the
individual proof, not to the conjecture: a statement can carry a conditional
proof and an unconditional one at once, and Erdős 427 does. -/
public structure FormalProofInfo where
  kind : String
  link : String
  conditions : List String

public def FormalProofInfo.toJson (proof : FormalProofInfo) : Json :=
  Json.mkObj
    [("kind", Lean.toJson proof.kind),
     ("link", Lean.toJson proof.link),
     ("conditions", Lean.toJson proof.conditions)]

/-- A key that orders the proofs of one declaration deterministically.

The attribute state is a `HashSet`, so it does not preserve the order the
annotations were written in. Conditions are part of the key: two proofs may
share kind and link and differ only in what they assume. -/
public def FormalProofInfo.sortKey (proof : FormalProofInfo) : String :=
  proof.kind ++ " " ++ proof.link ++ " " ++ String.intercalate "," proof.conditions

/-- Drop the compiler's auxiliary components (`_proof_1`, `match_1`, private
prefixes), so a reached declaration is reported by the name a reader wrote. -/
def userFacingName (n : Name) : Name := Id.run do
  let mut n := privateToUserName n
  while n.isInternal && !n.isAnonymous do
    n := n.getPrefix
  return n

/-- Whether the statement or the proof of `declName` itself contains `sorry`. This is about
`declName` alone: a proof that only calls a lemma proved by `sorry` does not count. -/
def hasOwnSorry (declName : Name) : CoreM Bool := do
  let env := (← getEnv).setExporting false
  let some info := env.find? declName | return false
  return info.type.hasSorry || (info.value? (allowOpaque := true)).any (·.hasSorry)

/-- The open statements reached from `declName`, as user-facing names.

A declaration whose own statement or proof is `sorry` is included, even when it
is `declName` itself or an auxiliary that `userFacingName` maps back to
`declName` (for example a `_proof_` lemma from `as_aux_lemma`). The public
`openSteps` erases that self entry afterwards.

A problem is stated once, with `sorry`. Anything that uses it, a variant, a
reduction, a test, rests on it, and this names it, so the open step is read
off the environment rather than restated or re-solved elsewhere.

The walk only enters declarations whose axioms include `sorryAx`. Those are a
lookup for imported declarations, so the rest of Mathlib is never traversed. -/
private partial def openStepsCore (declName : Name) : CoreM (Array Name) := do
  let env := (← getEnv).setExporting false
  let rec visit (c : Name) (s : NameSet × NameSet) : CoreM (NameSet × NameSet) := do
    let (seen, found) := s
    if seen.contains c || c == ``sorryAx then return s
    let seen := seen.insert c
    unless (← collectAxioms c).contains ``sorryAx do return (seen, found)
    let some info := env.find? c | return (seen, found)
    let value? := info.value? (allowOpaque := true)
    let found :=
      if info.type.hasSorry || value?.any (·.hasSorry) then
        found.insert (userFacingName c)
      else found
    let mut s := (seen, found)
    for d in info.type.getUsedConstants ++ (value?.map (·.getUsedConstants)).getD #[] do
      s ← visit d s
    if let .inductInfo v := info then
      for d in v.ctors do s ← visit d s
    return s
  let (_, found) ← visit declName ({}, {})
  return found.toArray.qsort Name.lt

/-- The open statements `declName` rests on: every declaration its statement or
proof reaches, through any number of steps, whose own statement or proof is
`sorry`. `declName` itself is not listed, even when the `sorry` lives in an
auxiliary that `userFacingName` maps back to it.

An empty result does not mean `declName` is settled: `declName` may itself be
proved by `sorry`, or Lean may have put that `sorry` in a generated auxiliary
proof. Use `restsOn` for that, which keeps the self entry. -/
def openSteps (declName : Name) : CoreM (Array Name) := do
  return (← openStepsCore declName).filter (· != userFacingName declName)

/-- The axioms every Mathlib proof may rest on. -/
def standardAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]

/-- Everything `declName` rests on beyond `standardAxioms`:

* `declName` itself, first, when its own statement or proof is `sorry`, or when
  Lean put that `sorry` in a generated auxiliary that `userFacingName` maps back
  to `declName` (for example `as_aux_lemma`);
* the other open statements of `openSteps`, by name;
* `native` when native evaluation (`native_decide`, `decide +native`) was used, whose
  per-proof auxiliary axioms Lean names `…._native.….ax_<n>`;
* any other axiom, by name.

`sorryAx` itself is not listed: the open statements say where it comes from.

Empty if and only if `#print axioms declName` (`Lean.collectAxioms`) shows only
the standard axioms: the statement is settled. In particular, an open statement
with no other dependencies is not empty, it lists itself. -/
def restsOn (declName : Name) : CoreM (Array String) := do
  let axioms := (← collectAxioms declName).filter
    fun a => a != ``sorryAx && !standardAxioms.contains a
  let isNative (a : Name) := a.components.contains `_native
  let steps := ← openStepsCore declName
  let self := userFacingName declName
  let own := if steps.contains self then #[self] else #[]
  let othersOpen := steps.filter (· != self)
  let native := if axioms.any isNative then #["native"] else #[]
  let others := (axioms.filter (!isNative ·)).map Name.toString
  return (own ++ othersOpen).map Name.toString ++ native ++ others

/-- What `extract_names` records as a theorem's `restsOn`: `restsOn declName`, or nothing
when that lists `declName` itself. Such a declaration is open, whether its own proof is
`sorry` or Lean put the `sorry` in a generated auxiliary that `userFacingName` maps back to it
(for example `as_aux_lemma`), so it has no sorry-free proof and `hasSorryFreeProof` says so.
A proof that only uses a separate open declaration still records that declaration. -/
def exportedRestsOn (declName : Name) : CoreM (Array String) := do
  -- Cheap check first: an own `sorry` makes `restsOn` list the declaration anyway.
  if ← hasOwnSorry declName then return #[]
  let steps ← restsOn declName
  if steps.contains (userFacingName declName).toString then return #[]
  return steps

end FormalConjectures.Metadata
end
