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
public meta import Lean.Elab.Declaration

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

/-- Whether a name has the form `<prefix>.answer` with a non-anonymous prefix. -/
def isAnswerName : Name → Bool
  | .str p "answer" => !p.isAnonymous
  | _ => false

/-- Computes the namespace-resolved base name for a declaration's `declId`, if it has one. -/
def getDeclBaseName? (ns : Name) (decl : Syntax) : Option Name :=
  match decl.find? (·.isOfKind ``Lean.Parser.Command.declId) with
  | some declId =>
    let (shortName, _) := Lean.Elab.expandDeclIdCore declId
    some <|
      if (`_root_).isPrefixOf shortName then
        shortName.replacePrefix `_root_ .anonymous
      else
        ns ++ shortName
  | none => none

/-- Whether a declaration's own identifier is named `<prefix>.answer` (after stripping `_root_`). -/
def isAnswerDef (decl : Syntax) : Bool :=
  (getDeclBaseName? .anonymous decl).any isAnswerName

/-- Records each `.answer` placeholder definition's declaration-local `linter.style.stubs`
setting in the environment. Updated from a `command_elab` wrapper rather than a `Linter` so
entries follow command snapshots and survive `withoutModifyingEnv` in `runLintersAsync`. -/
private initialize answerStubOptionExt : EnvExtension (Std.HashMap Name Bool) ←
  registerEnvExtension (pure {})

/-- Whether `cinfo` is a definition whose value contains `sorry`. -/
def isSorryDef (cinfo : ConstantInfo) : Bool :=
  match cinfo with
  | .defnInfo info => info.value.hasSorry
  | _ => false

/-- Whether `stx` is a declaration syntax node whose kind may introduce an `.answer` stub. -/
private def isAnswerDeclKind (stx : Syntax) : Bool :=
  if stx.getKind != ``Lean.Parser.Command.declaration then
    false
  else
    let kind := stx[1].getKind
    kind == ``Lean.Parser.Command.definition ||
    kind == ``Lean.Parser.Command.abbrev ||
    kind == ``Lean.Parser.Command.instance ||
    kind == ``Lean.Parser.Command.structure

/-- Whether `stx` is a declaration syntax node whose `.answer` stub option should be tracked. -/
def isTrackedAnswerDecl (ns : Name) (stx : Syntax) : Bool :=
  isAnswerDeclKind stx && (getDeclBaseName? ns stx[1]).any isAnswerName

/-- Records `enabled` in `answerStubOptionExt` for the elaborated constant corresponding to a
tracked `.answer` declaration `stx`, if its value contains `sorry`. -/
def recordAnswerStubOption (ns : Name) (enabled : Bool) (stx : Syntax) : CommandElabM Unit := do
  let some baseName := getDeclBaseName? ns stx[1] | return
  let env ← getEnv
  let privName := mkPrivateName env baseName
  let targetName? :=
    if env.constants.map₂.contains baseName then
      some baseName
    else if env.constants.map₂.contains privName then
      some privName
    else
      none
  if let some declName := targetName? then
    if (env.constants.map₂.find? declName).any isSorryDef then
      modifyEnv fun env => answerStubOptionExt.modifyState env (·.insert declName enabled)

/-- Wraps `Lean.Elab.Command.elabDeclaration` to record the declaration-local
`linter.style.stubs` setting for `.answer` placeholder definitions in `answerStubOptionExt`. -/
@[command_elab Lean.Parser.Command.declaration, incremental]
def elabDeclarationTrackAnswerStubs : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  if !isTrackedAnswerDecl ns stx then
    Lean.Elab.Command.elabDeclaration stx
    return
  -- Distinguish `def foo.answer` (expanded by `expandNamespacedDeclaration`) from a bare
  -- `def answer` inside a `namespace Foo` block, which `checkDecl` already reports immediately.
  let ctx ← read
  let isDotted :=
    isAnswerDef stx[1] ||
    ctx.macroStack.any fun entry =>
      isAnswerDeclKind entry.before && isAnswerDef entry.before[1]
  let linterOpts ← getLinterOptions
  let enabled := isDotted && getLinterValue linter.style.stubs linterOpts
  withoutCommandIncrementality true <| Lean.Elab.Command.elabDeclaration stx
  recordAnswerStubOption ns enabled stx

/-- Wraps `Lean.Elab.Command.elabMutual` to record the block's `linter.style.stubs` setting for
any `.answer` placeholder definitions declared inside a `mutual` block. -/
@[command_elab Lean.Parser.Command.mutual, incremental]
def elabMutualTrackAnswerStubs : CommandElab := fun stx => do
  let ns ← getCurrNamespace
  let tracked := stx[1].getArgs.filter (isTrackedAnswerDecl ns)
  if tracked.isEmpty then
    Lean.Elab.Command.elabMutual stx
    return
  let blockEnabled := getLinterValue linter.style.stubs (← getLinterOptions)
  withoutCommandIncrementality true <| Lean.Elab.Command.elabMutual stx
  for arg in tracked do
    let enabled := if isAnswerDef arg[1] then blockEnabled else false
    recordAnswerStubOption ns enabled arg

/-- Checks all `.answer` placeholder definitions declared in the current module against
`@[question value]` theorems at end of input, honoring each declaration's recorded
`linter.style.stubs` setting. -/
def checkPendingAnswers (eoiStx : Syntax) : CommandElabM Unit := do
  let env ← getEnv
  let qMap := ProblemAttributes.questionExt.getState env
  let optMap := answerStubOptionExt.getState env
  let defaultEnabled := getLinterValue linter.style.stubs (← getLinterOptions)
  for (declName, cinfo) in env.constants.map₂.toList do
    let cleanName := privateToUserName declName
    if isAnswerName cleanName && isSorryDef cinfo then
      if optMap[declName]?.getD defaultEnabled then
        let isPairedValueQuestion :=
          qMap[declName.getPrefix]? == some ProblemAttributes.QuestionKind.value ||
          qMap[cleanName.getPrefix]? == some ProblemAttributes.QuestionKind.value
        if !isPairedValueQuestion then
          Lean.Linter.logLint linter.style.stubs eoiStx
            "Placeholder definitions ending in `.answer` are only allowed for `@[question value]` theorems."

/-- Checks a declaration command for stubs, placeholder definitions, and axioms. -/
def checkDecl (stx : Syntax) : CommandElabM Unit := do
  if stx.getKind == ``Lean.Parser.Command.declaration then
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
      if hasSorry decl && !isAnswerDef decl then
        logLintIf linter.style.stubs stx
          "Placeholder definitions (e.g., `def foo : Type := sorry`) are not allowed."

/-- The stub linter checks that no `opaque`, `axiom`, or `def ... := sorry` definitions are present. -/
def stubLinter : Linter where
  run := withSetOptionIn fun stx => do
    if stx.isOfKind ``Lean.Parser.Command.eoi then
      checkPendingAnswers stx
    else if stx.getKind == ``Lean.Parser.Command.mutual then
      for arg in stx[1].getArgs do
        checkDecl arg
    else
      checkDecl stx

initialize do
  addLinter stubLinter

end StubLinter
