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

public import Mathlib.Tactic.Linter.Header

/-!
# The Import Linter

This file implements a linter that enforces import conventions in `FormalConjectures`:

1. **Disallow direct `Mathlib` and `FormalConjecturesForMathlib` imports**: Problem files in
   `FormalConjectures` must not import `Mathlib`, `Mathlib.*`, `FormalConjecturesForMathlib`,
   or any `FormalConjecturesForMathlib.*` module directly. They should use
   `import FormalConjecturesUtil` instead.
2. **Require `FormalConjecturesUtil`**: Problem files in `FormalConjectures` must
   import `FormalConjecturesUtil`.
3. **Exclude Tau Ceti**: Imports must not bring in `TauCeti` or
   `FormalConjecturesWithTauCeti`, directly or transitively.
-/

public meta section

open Lean Elab Command Linter

register_option linter.style.imports : Bool := {
  defValue := false
  descr := "enable the import style linter"
}

namespace ImportLinter

/-- Warns when imports cross the boundary into the Tau Ceti library.
`importedModules` contains the actual transitive imports when checking a file.
-/
def checkTauCetiImports (importIds : Array Syntax) (importedModules : Array Name := #[])
    (firstCmdStx : Syntax := .missing) : CommandElabM Unit := do
  let forbidden := importIds.filter fun imp =>
    imp.getId.getRoot == `TauCeti || imp.getId.getRoot == `FormalConjecturesWithTauCeti
  for imp in forbidden do
    logLintIf linter.style.imports imp
      m!"Imports from '{imp.getId}' are disallowed in 'FormalConjectures'. \
         Put statements using Tau Ceti in 'FormalConjecturesWithTauCeti' instead."
  if forbidden.isEmpty && importedModules.any (fun mod =>
      mod.getRoot == `TauCeti || mod.getRoot == `FormalConjecturesWithTauCeti) then
    logLintIf linter.style.imports (importIds[0]? |>.getD firstCmdStx)
      "Imports in 'FormalConjectures' must not depend transitively on Tau Ceti. \
       Put statements using Tau Ceti in 'FormalConjecturesWithTauCeti' instead."

/-- Checks an array of import identifiers against Formal Conjectures import rules. -/
def checkImports (importIds : Array Syntax) (isFormalConjecturesModule : Bool := true)
    (firstCmdStx : Syntax := .missing) (importedModules : Array Name := #[]) :
    CommandElabM Unit := do
  if isFormalConjecturesModule then
    checkTauCetiImports importIds importedModules firstCmdStx
  for imp in importIds do
    let modName := imp.getId
    if modName == `Mathlib || modName.getRoot == `Mathlib then
      Linter.logLintIf linter.style.imports imp
        m!"Direct imports from 'Mathlib' (such as '{modName}') are disallowed in 'FormalConjectures'. \
           Use 'import FormalConjecturesUtil' instead."
    if modName == `FormalConjecturesForMathlib || modName.getRoot == `FormalConjecturesForMathlib then
      Linter.logLintIf linter.style.imports imp
        m!"Direct imports from 'FormalConjecturesForMathlib' (such as '{modName}') are disallowed in 'FormalConjectures'. \
           Use 'import FormalConjecturesUtil' instead."

  if isFormalConjecturesModule then
    let hasUtil := importIds.any fun id ↦ id.getId == `FormalConjecturesUtil
    unless hasUtil do
      let targetStx := importIds[0]? |>.getD firstCmdStx
      Linter.logLintIf linter.style.imports targetStx
        "Files in 'FormalConjectures' must import 'FormalConjecturesUtil'."

/-- Files whose header has already been checked by this linter. -/
private initialize checkedFiles : IO.Ref (Std.HashSet String) ← IO.mkRef {}

/-- The import linter ensures that:
- Files in `FormalConjectures` do not import `Mathlib`, `Mathlib.*`, `FormalConjecturesForMathlib`, or `FormalConjecturesForMathlib.*` directly.
- Files in `FormalConjectures` import `FormalConjecturesUtil`.
- Files in `FormalConjectures` do not import Tau Ceti, directly or transitively.
-/
def importLinter : Linter where run := withSetOptionIn fun stx ↦ do
  if stx.getKind == ``Lean.Parser.Command.moduleDoc then return
  unless getLinterValue linter.style.imports (← getLinterOptions) do return
  if (← get).messages.hasErrors then return
  let fileName ← getFileName
  let mainModule ← getMainModule
  unless mainModule.getRoot == `FormalConjectures do return
  let checked ← checkedFiles.get
  if checked.contains fileName then return
  checkedFiles.modify (·.insert fileName)

  let fm ← getFileMap
  let (headerStx, _) ← Parser.parseHeader { inputString := fm.source, fileName := fileName, fileMap := fm }
  let importIds := Mathlib.Linter.getImportIds headerStx
  let importedModules := (← getEnv).header.moduleNames
  if fileName.endsWith "All.lean" then
    checkTauCetiImports importIds importedModules stx
  else
    checkImports importIds (isFormalConjecturesModule := true) stx importedModules

initialize addLinter importLinter

/-- A command to test import validation on a simulated header string. -/
elab "#check_imports " headerStr:str : command => do
  let s := headerStr.getString
  let fm : FileMap := { source := s, positions := #[0] }
  let (headerStx, _) ← Parser.parseHeader { inputString := s, fileName := "test.lean", fileMap := fm }
  let importIds := Mathlib.Linter.getImportIds headerStx
  checkImports importIds (isFormalConjecturesModule := true) headerStr

end ImportLinter
