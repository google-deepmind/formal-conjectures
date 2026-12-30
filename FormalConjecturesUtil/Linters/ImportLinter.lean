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

public meta import Lean.Elab.Import
public meta import FormalConjecturesUtil.Linters.StandardLibraries
public import Mathlib

/-!
# The Import Linter

This file enforces import conventions in all three problem libraries.
The first four rules apply to all three libraries:

1. **Disallow direct `Mathlib` and `FormalConjecturesForMathlib` imports**: Problem files must not
   import `Mathlib`, `Mathlib.*`, `FormalConjecturesForMathlib`, or any
   `FormalConjecturesForMathlib.*` module directly. They should use `import FormalConjecturesUtil`
   instead.
2. **Require `FormalConjecturesUtil`**: Problem files must import `FormalConjecturesUtil`.

3. **Keep `meta import`s narrow**: A `meta import` does not bring any declarations into scope;
   it only loads the compiled code of the imported module (and of its transitive imports), which
   is what `native_decide` and `#eval` need under the module system. `meta import`s are therefore
   exempt from the first rule, but they must name the module defining the evaluated declaration:
   `meta import FormalConjecturesUtil`, `meta import FormalConjecturesForMathlib` and
   `meta import Mathlib` load the compiled code of the whole library and are disallowed.
4. **Require modules**: Problem files must be modules, and they must import
   `FormalConjecturesUtil` with `public import`. In a module, a plain `import` is private, so the
   statements of public declarations cannot use it.
5. **Use standard dependencies**: Imports in `FormalConjectures` and
   `FormalConjecturesExperimental` must come from Mathlib's dependency libraries or the
   three core FC libraries, directly and transitively. Experimental files may also import
   other experimental modules.
   Mathlib's libraries are discovered when this module is compiled and stored in the environment.
-/

public meta section

open Lean Elab Command Linter

register_option linter.style.imports : Bool := {
  defValue := false
  descr := "enable the import style linter"
}

namespace ImportLinter

-- Record Mathlib's dependency graph once, without including other imports of this module.
-- The extension is initialized in a separate module so it is available to this command.
run_cmd do
  let env ← getEnv
  let mut pending := #[`Mathlib]
  let mut seen : NameSet := {}
  while !pending.isEmpty do
    let mod := pending.back!
    pending := pending.pop
    if seen.contains mod then continue
    seen := seen.insert mod
    -- Lean can omit erased imports from the environment; their library roots still count.
    let some idx := env.getModuleIdx? mod | continue
    pending := pending ++ env.header.moduleData[idx.toNat]!.imports.map (·.module)
  let libraries := seen.toArray.foldl (fun libraries mod => libraries.insert mod.getRoot)
    ({} : NameSet)
  for library in libraries do
    modifyEnv fun env => standardLibraries.addEntry env library

/-- Core FC modules and libraries discovered from Mathlib are permitted in problem files. -/
def isStandardImport (env : Environment) (mod : Name) : Bool :=
  (standardLibraries.getState env).contains mod.getRoot ||
    mod.getRoot ∈ [`FormalConjectures, `FormalConjecturesUtil, `FormalConjecturesForMathlib]

/-- Warns about direct and transitive imports outside the standard library allowlist.
`importedModules` contains the actual transitive imports when checking a file.
-/
def checkStandardImports (importIds : Array Syntax) (importedModules : Array Name := #[])
    (firstCmdStx : Syntax := .missing) (moduleRoot : Name := `FormalConjectures) : CommandElabM Unit := do
  let env ← getEnv
  let allowed (mod : Name) := isStandardImport env mod ||
    (moduleRoot == `FormalConjecturesExperimental && mod.getRoot == moduleRoot)
  let forbidden := importIds.filter fun imp => !allowed imp.getId
  for imp in forbidden do
    logLintIf linter.style.imports imp
      m!"Imports from '{imp.getId}' are disallowed in '{moduleRoot}'. \
         Put statements with non-Mathlib dependencies in 'FormalConjecturesFrontier' instead."
  if forbidden.isEmpty then
    if let some mod := importedModules.find? (fun mod => !allowed mod) then
      logLintIf linter.style.imports (importIds[0]? |>.getD firstCmdStx)
        m!"Imports in '{moduleRoot}' depend transitively on nonstandard library module '{mod}'. \
           Put statements with non-Mathlib dependencies in 'FormalConjecturesFrontier' instead."

/--
An `import` of a parsed header, retaining its syntax node.

TODO(v4.34.0): Replace `ImportRef`, `ImportRef.getIdent`, and `headerToImportRefs` with
`ImportGraph.Lean.headerToImportRefs` from `ImportGraph.Imports.Pretty`
(added in `leanprover-community/import-graph#133`).
-/
structure ImportRef extends Import where
  /-- The syntax node of the `import` statement. -/
  stx : TSyntax ``Parser.Module.import
deriving Repr, Inhabited, BEq

/-- Extracts the module identifier from an `ImportRef`. -/
def ImportRef.getIdent (i : ImportRef) : Ident :=
  match i.stx with
  | `(Parser.Module.import| $[public]? $[meta]? import $[all]? $n:ident) => n
  | _ => ⟨.missing⟩

/-- Collects every `import` of a parsed header, with its modifiers and syntax. -/
def headerToImportRefs (header : TSyntax ``Parser.Module.header) : Array ImportRef :=
  match header with
  | `(Parser.Module.header| $[module%$moduleTk]? $[prelude]? $imports*) =>
    imports.map fun
      | stx@`(Parser.Module.import|
          $[public%$publicTk]? $[meta%$metaTk]? import $[all%$allTk]? $n:ident) =>
        { module := n.getId
          importAll := allTk.isSome
          isExported := publicTk.isSome || moduleTk.isNone
          isMeta := metaTk.isSome
          stx := ⟨stx⟩ }
      | _ => { module := `illformedStx, stx := ⟨.missing⟩ }
  | _ => #[{ module := `illformedStx, stx := ⟨.missing⟩ }]

/--
Checks a parsed header against the Formal Conjectures import rules. `meta` imports are exempt
from the rules on direct `Mathlib` and `FormalConjecturesForMathlib` imports.
Core and experimental files are restricted to standard dependencies.
-/
def checkImports (header : HeaderSyntax) (moduleRoot : Name := `FormalConjectures)
    (firstCmdStx : Syntax := .missing) (importedModules : Array Name := #[]) :
    CommandElabM Unit := do
  let imports := headerToImportRefs header
  if moduleRoot ∈ [`FormalConjectures, `FormalConjecturesExperimental] then
    checkStandardImports (imports.map (·.getIdent.raw)) importedModules firstCmdStx moduleRoot
  for imp in imports do
    let modName := imp.module
    if imp.isMeta then
      if modName ∈ [`FormalConjecturesUtil, `FormalConjecturesForMathlib, `Mathlib] then
        Linter.logLintIf linter.style.imports imp.getIdent
          m!"'meta import {modName}' loads the compiled code of the whole library. \
             Instead, 'meta import' only the module defining the declaration that is evaluated \
             (for example by 'native_decide')."
      continue
    if modName == `Mathlib || modName.getRoot == `Mathlib then
      Linter.logLintIf linter.style.imports imp.getIdent
        m!"Direct imports from 'Mathlib' (such as '{modName}') are disallowed in '{moduleRoot}'. \
           Use 'import FormalConjecturesUtil' instead."
    if modName == `FormalConjecturesForMathlib || modName.getRoot == `FormalConjecturesForMathlib then
      Linter.logLintIf linter.style.imports imp.getIdent
        m!"Direct imports from 'FormalConjecturesForMathlib' (such as '{modName}') are disallowed in '{moduleRoot}'. \
           Use 'import FormalConjecturesUtil' instead."

  let targetStx := imports[0]?.map (·.getIdent.raw) |>.getD firstCmdStx
  unless header.isModule do
    Linter.logLintIf linter.style.imports targetStx
      m!"Files in '{moduleRoot}' must be modules. Add 'module' before the imports, use \
       'public import FormalConjecturesUtil', and add '@[expose] public section' after the \
       module docstring."
  match imports.find? fun imp ↦ !imp.isMeta && imp.module == `FormalConjecturesUtil with
  | none =>
    Linter.logLintIf linter.style.imports targetStx
      m!"Files in '{moduleRoot}' must import 'FormalConjecturesUtil'."
  | some util =>
    if !util.isExported then
      Linter.logLintIf linter.style.imports util.getIdent
        "Use 'public import FormalConjecturesUtil'. In a module, a plain 'import' is private, \
         so the statements of public declarations cannot use it."

/-- Files whose header has already been checked by this linter. -/
private initialize checkedFiles : IO.Ref (Std.HashSet String) ← IO.mkRef {}

/-- Checks import conventions in all problem libraries. Only frontier files may use
additional dependencies. Generated `All.lean` files are exempt from shared header checks. -/
def importLinter : Linter where run := withSetOptionIn fun stx ↦ do
  if stx.getKind == ``Lean.Parser.Command.moduleDoc then return
  unless getLinterValue linter.style.imports (← getLinterOptions) do return
  if (← get).messages.hasErrors then return
  let fileName ← getFileName
  let mainModule ← getMainModule
  unless mainModule.getRoot ∈
      [`FormalConjectures, `FormalConjecturesFrontier, `FormalConjecturesExperimental] do return
  let checked ← checkedFiles.get
  if checked.contains fileName then return
  checkedFiles.modify (·.insert fileName)

  let fm ← getFileMap
  let (headerStx, _) ← Parser.parseHeader { inputString := fm.source, fileName := fileName, fileMap := fm }
  let importedModules := (← getEnv).header.moduleNames
  if fileName.endsWith "All.lean" then
    if mainModule.getRoot ∈ [`FormalConjectures, `FormalConjecturesExperimental] then
      checkStandardImports ((headerToImportRefs headerStx).map (·.getIdent.raw))
        importedModules stx mainModule.getRoot
  else
    checkImports headerStx mainModule.getRoot stx importedModules

initialize addLinter importLinter

/-- Tests a simulated header in the given library (default: `FormalConjectures`). -/
syntax "#check_imports " str (" in " ident)? : command

elab_rules : command
  | `(#check_imports $headerStr:str $[in $moduleRoot:ident]?) => do
    let s := headerStr.getString
    let fm : FileMap := { source := s, positions := #[0] }
    let (headerStx, _) ← Parser.parseHeader { inputString := s, fileName := "test.lean", fileMap := fm }
    checkImports headerStx (moduleRoot.map (·.getId) |>.getD `FormalConjectures) headerStr

end ImportLinter
