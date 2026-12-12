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

public meta import FormalConjecturesUtil.Metadata

/-! Tests for `FormalConjectures.Metadata.hasOwnSorry`, `openSteps` and `restsOn`. -/

@[expose] public section

namespace OpenStepsTest

theorem stated : 1 = 1 := by
  sorry

theorem reduction : 1 = 1 ∧ True := ⟨stated, trivial⟩

theorem twoSteps : True ∧ (1 = 1 ∧ True) := ⟨trivial, reduction⟩

/-- Proved by `sorry`, and it also uses an open statement. -/
theorem alsoOpen : 1 = 1 ∧ True := by
  have _ := stated
  sorry

theorem proved : 2 = 2 := rfl

theorem computed : 2 + 2 = 4 := by native_decide

/-- Lean puts the `sorry` in a generated auxiliary (`viaAux._proof_1_1`). -/
theorem viaAux : True := by
  as_aux_lemma =>
    exact sorry

/-- Auxiliary `sorry`, and it also uses an open statement. -/
theorem viaAuxAndOpen : True ∧ (1 = 1) := by
  as_aux_lemma =>
    exact ⟨sorry, stated⟩

/-- Well-founded recursion whose `decreasing_by` is `sorry`. The `sorry` is
inlined into the definition, so `hasOwnSorry` already sees it. -/
def viaDecreasing : Nat → Nat
  | 0 => 0
  | n + 1 => viaDecreasing n
decreasing_by
  sorry

/-- A finished-looking proof that only uses a declaration whose `sorry` is in an
auxiliary. -/
theorem usesViaAux : True := viaAux

end OpenStepsTest

open Lean FormalConjectures.Metadata in
run_meta do
  -- A proof that reaches an open statement names it, through any number of steps.
  guard <| (← openSteps ``OpenStepsTest.reduction) == #[``OpenStepsTest.stated]
  guard <| (← openSteps ``OpenStepsTest.twoSteps) == #[``OpenStepsTest.stated]
  -- An open statement does not list itself, even when the `sorry` is in an auxiliary
  -- that `userFacingName` maps back to the declaration, and a finished proof rests on
  -- nothing.
  guard <| (← openSteps ``OpenStepsTest.stated) == #[]
  guard <| (← openSteps ``OpenStepsTest.viaAux) == #[]
  guard <| (← openSteps ``OpenStepsTest.viaAuxAndOpen) == #[``OpenStepsTest.stated]
  guard <| (← openSteps ``OpenStepsTest.viaDecreasing) == #[]
  guard <| (← openSteps ``OpenStepsTest.usesViaAux) == #[``OpenStepsTest.viaAux]
  guard <| (← openSteps ``OpenStepsTest.proved) == #[]
  -- `hasOwnSorry` is about the declaration alone, not what it reaches, and not a
  -- generated auxiliary.
  guard <| (← hasOwnSorry ``OpenStepsTest.stated)
  guard <| (← hasOwnSorry ``OpenStepsTest.alsoOpen)
  guard <| (← hasOwnSorry ``OpenStepsTest.viaDecreasing)
  guard <| !(← hasOwnSorry ``OpenStepsTest.reduction)
  guard <| !(← hasOwnSorry ``OpenStepsTest.proved)
  guard <| !(← hasOwnSorry ``OpenStepsTest.viaAux)
  guard <| !(← hasOwnSorry ``OpenStepsTest.viaAuxAndOpen)
  guard <| !(← hasOwnSorry ``OpenStepsTest.usesViaAux)
  -- `restsOn` adds what is beyond the standard axioms; native evaluation shows as `native`.
  guard <| (← restsOn ``OpenStepsTest.reduction) == #["OpenStepsTest.stated"]
  -- A declaration whose own proof is `sorry`, or whose `sorry` lives in an auxiliary
  -- of its own, lists itself, so an empty result is never returned for an open
  -- statement. Its other open steps follow.
  guard <| (← restsOn ``OpenStepsTest.stated) == #["OpenStepsTest.stated"]
  guard <| (← restsOn ``OpenStepsTest.alsoOpen) ==
    #["OpenStepsTest.alsoOpen", "OpenStepsTest.stated"]
  guard <| (← restsOn ``OpenStepsTest.viaAux) == #["OpenStepsTest.viaAux"]
  guard <| (← restsOn ``OpenStepsTest.viaAuxAndOpen) ==
    #["OpenStepsTest.viaAuxAndOpen", "OpenStepsTest.stated"]
  guard <| (← restsOn ``OpenStepsTest.viaDecreasing) == #["OpenStepsTest.viaDecreasing"]
  guard <| (← restsOn ``OpenStepsTest.usesViaAux) == #["OpenStepsTest.viaAux"]
  guard <| (← restsOn ``OpenStepsTest.proved) == #[]
  guard <| (← restsOn ``OpenStepsTest.computed) == #["native"]
  -- `restsOn` is empty exactly when `#print axioms` shows only `standardAxioms`
  -- (no `sorryAx`, no native or other axioms).
  let fixtures : Array Name :=
    #[``OpenStepsTest.stated, ``OpenStepsTest.reduction, ``OpenStepsTest.twoSteps,
      ``OpenStepsTest.alsoOpen, ``OpenStepsTest.proved, ``OpenStepsTest.computed,
      ``OpenStepsTest.viaAux, ``OpenStepsTest.viaAuxAndOpen,
      ``OpenStepsTest.viaDecreasing,
      ``OpenStepsTest.usesViaAux]
  for n in fixtures do
    let onlyStandard := (← collectAxioms n).all (standardAxioms.contains ·)
    guard <| (← restsOn n).isEmpty == onlyStandard
  -- `exportedRestsOn` is what `extract_names` writes. A declaration that is open itself,
  -- whether its `sorry` is in its own proof or in a generated auxiliary of it, records
  -- nothing (`hasSorryFreeProof` is false), while a proof that uses a separate open
  -- declaration names it.
  guard <| (← exportedRestsOn ``OpenStepsTest.viaAux) == #[]
  guard <| (← exportedRestsOn ``OpenStepsTest.usesViaAux) == #["OpenStepsTest.viaAux"]
  guard <| (← exportedRestsOn ``OpenStepsTest.viaAuxAndOpen) == #[]
  guard <| (← exportedRestsOn ``OpenStepsTest.stated) == #[]
  guard <| (← exportedRestsOn ``OpenStepsTest.alsoOpen) == #[]
  guard <| (← exportedRestsOn ``OpenStepsTest.viaDecreasing) == #[]
  guard <| (← exportedRestsOn ``OpenStepsTest.reduction) == #["OpenStepsTest.stated"]
  guard <| (← exportedRestsOn ``OpenStepsTest.twoSteps) == #["OpenStepsTest.stated"]
  guard <| (← exportedRestsOn ``OpenStepsTest.computed) == #["native"]
  guard <| (← exportedRestsOn ``OpenStepsTest.proved) == #[]
  -- The exported field never lists the theorem itself.
  for n in fixtures do
    guard <| !(← exportedRestsOn n).contains (userFacingName n).toString
