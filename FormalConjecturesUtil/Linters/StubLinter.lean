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

public import FormalConjecturesUtil.Attributes.Basic
public import Mathlib.Tactic.Linter.Header

/-! # The Stub Linter

The `StubLinter` ensures that no stubs, placeholder definitions (e.g. `opaque`, `def ... := sorry`),
or new axioms are introduced in the repository.

The one allowed placeholder is the unknown of a value question: a definition named
`<theorem>.answer` whose value is `sorry` until the question is answered (see the `question`
attribute).
-/

public meta section

open Lean Elab Meta Linter Command Parser Term

register_option linter.style.stubs : Bool := {
  defValue := false
  descr := "enable the linter to forbid stubs, placeholder definitions, and axioms"
}

namespace StubLinter

/-- Checks whether a syntax node contains `sorry`, `admit`, or `sorryAx`. -/
def hasSorry (stx : Syntax) : Bool :=
  stx.find? (fun s =>
    s.isOfKind ``Lean.Parser.Term.sorry ||
    s.isOfKind ``Lean.Parser.Tactic.tacticSorry ||
    s.isOfKind ``Lean.Parser.Tactic.tacticAdmit ||
    (s.isIdent && (s.getId == `sorry || s.getId == `sorryAx ||
                   s.getId.eraseMacroScopes == `sorry || s.getId.eraseMacroScopes == `sorryAx))
  ) != none

/-- Returns the `declId` syntax node if `decl` is named `<theorem>.answer`
(ending in `.answer` with a non-anonymous prefix after stripping `_root_`). -/
def answerDeclId? (decl : Syntax) : Option Syntax :=
  match decl.find? (·.isOfKind ``Lean.Parser.Command.declId) with
  | some declId =>
    let (shortName, _) := Lean.Elab.expandDeclIdCore declId
    let cleanShort :=
      if (`_root_).isPrefixOf shortName then
        shortName.replacePrefix `_root_ .anonymous
      else
        shortName
    if cleanShort.getString! == "answer" && !cleanShort.getPrefix.isAnonymous then
      some declId
    else
      none
  | none => none

/-- Whether a definition is named `<theorem>.answer`. -/
def isAnswerDef (decl : Syntax) : Bool :=
  (answerDeclId? decl).isSome

/-- Resolves the full environment name of a declaration from its modifiers and `declId`. -/
def resolveDeclName (mods : TSyntax ``Lean.Parser.Command.declModifiers)
    (declId : Syntax) : CommandElabM Name := do
  let modifiers ← elabModifiers mods
  let (shortName, _) := Lean.Elab.expandDeclIdCore declId
  let declName ←
    if (`_root_).isPrefixOf shortName then
      pure <| shortName.replacePrefix `_root_ .anonymous
    else
      pure <| (← getCurrNamespace) ++ shortName
  let env ← getEnv
  return if modifiers.isPrivate then mkPrivateName env declName else declName

/-- Pending `.answer` definitions containing `sorry` in the current module,
stored in the environment so they follow command snapshots and are verified
against `ProblemAttributes.questionExt` at end of input. -/
private initialize pendingAnswersExt : EnvExtension (Array (Name × Syntax)) ←
  registerEnvExtension (pure #[])

/-- Checks all recorded `.answer` stubs for the current module against `@[question value]`
theorems. Uses `Lean.Linter.logLint` because `checkDecl` already filtered entries using
each declaration's own `linter.style.stubs` option. -/
def checkPendingAnswers : CommandElabM Unit := do
  let entries := pendingAnswersExt.getState (← getEnv)
  if entries.isEmpty then return
  let qMap := ProblemAttributes.questionExt.getState (← getEnv)
  for (declName, declStx) in entries do
    let thmName := declName.getPrefix
    if qMap[thmName]? != some ProblemAttributes.QuestionKind.value then
      Lean.Linter.logLint linter.style.stubs declStx
        "Placeholder definitions ending in `.answer` are only allowed for `@[question value]` theorems."

/-- Checks a declaration command for stubs, placeholder definitions, and axioms. -/
def checkDecl (stx : Syntax) : CommandElabM Unit := do
  if stx.getKind == ``Lean.Parser.Command.declaration then
    let mods : TSyntax ``Lean.Parser.Command.declModifiers := ⟨stx[0]⟩
    let decl := stx[1]
    let kind := decl.getKind
    if kind == ``Lean.Parser.Command.opaque then
      logLintIf linter.style.stubs stx
        "Placeholder definitions (e.g., `opaque foo : Type*`) are not allowed."
    else if kind == ``Lean.Parser.Command.axiom then
      logLintIf linter.style.stubs stx
        "New axioms (e.g., `axiom foo : ...`) are not allowed."
    else if kind == ``Lean.Parser.Command.definition ||
            kind == ``Lean.Parser.Command.abbrev ||
            kind == ``Lean.Parser.Command.instance ||
            kind == ``Lean.Parser.Command.structure then
      if hasSorry decl then
        match answerDeclId? decl with
        | some declId =>
          if getLinterValue linter.style.stubs (← getLinterOptions) then
            let declName ← resolveDeclName mods declId
            modifyEnv fun env => pendingAnswersExt.modifyState env (·.push (declName, declId))
        | none =>
          logLintIf linter.style.stubs stx
            "Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed."

/-- The stub linter checks that no `opaque`, `axiom`, or `def ... := sorry` definitions are present. -/
def stubLinter : Linter where
  run := withSetOptionIn fun stx => do
    if stx.isOfKind ``Lean.Parser.Command.eoi then
      checkPendingAnswers
    else if stx.getKind == ``Lean.Parser.Command.mutual then
      for arg in stx[1].getArgs do
        checkDecl arg
    else
      checkDecl stx

initialize do
  addLinter stubLinter

end StubLinter
