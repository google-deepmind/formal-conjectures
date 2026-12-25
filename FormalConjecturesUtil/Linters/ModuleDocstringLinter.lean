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
# The Module Docstring Linter

This file implements a linter that enforces module docstring hygiene:

1. **Missing module docstring**: warns when a file has no `/-! ... -/`
   block at all (detected on the first non-`moduleDoc` command).
2. **Duplicate module docstrings**: warns when a file has more than one
   `/-! ... -/` block (subsequent blocks should be regular `/- ... -/`
   comments).
-/

public section

open Lean Elab Meta Command Linter

register_option linter.style.moduleDocstring : Bool := {
  defValue := true
  descr := "enable the module docstring linter"
}

namespace ModuleDocstringLinter

private def checkModuleDocstring (checked : Bool) : Syntax → CommandElabM Bool :=
    withSetOptionIn fun stx ↦ do
  let env ← getEnv
  if stx.getKind == ``Lean.Parser.Command.moduleDoc then
    let numDocs := (getMainModuleDoc env).size + (getMainVersoModuleDocs env).snippets.size
    if numDocs > 1 then
      Lean.Linter.logLintIf linter.style.moduleDocstring stx
        "This file has more than one module docstring \
         (`/-! ... -/`). Only the first one is treated as \
         module documentation; convert additional ones to \
         regular comments (`/- ... -/`)."
    return checked
  unless checked do
    if (getMainModuleDoc env).isEmpty && (getMainVersoModuleDocs env).snippets.isEmpty then
      Lean.Linter.logLintIf linter.style.moduleDocstring stx
        "This file has no module docstring (`/-! ... -/`). \
         Add one after the imports to document the file."
  return true

/-- Track whether the first non-documentation command has been checked.
Lean passes this state in source order even when elaboration is asynchronous. -/
initialize moduleDocstringLinter : StatefulLinter Bool Unit ←
  registerStatefulLinter false (post := fun stx checked _ _ _ ↦ checkModuleDocstring checked stx)

end ModuleDocstringLinter
