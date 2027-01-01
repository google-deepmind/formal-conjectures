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

public meta import FormalConjecturesUtil.Linters.ModuleDocstringLinter

/-!
# Tests for the missing module docstring warning

A file without a module docstring should get one warning on its first command,
even when the same file is elaborated twice in the same process.
-/

open Lean in
run_cmd do
  let source := "-- No module docstring.\nnamespace First\nend First\nnamespace Later\nend Later\n"
  let env ← mkEmptyEnvironment
  let opts := linter.style.moduleDocstring.set (Elab.async.set {} true) true
  -- Reuse the filename so a process-wide cache would suppress the second warning.
  for pass in [1:3] do
    let (_, log) ← Elab.process source env opts (some "Missing.lean")
    let [msg] := log.toList
      | throwError "pass {pass}: expected one warning, got {log.toList.length} messages"
    let text ← msg.data.toString
    unless msg.severity == .warning && msg.pos.line == 2 && msg.pos.column == 0 &&
        text.startsWith "This file has no module docstring" do
      throwError "pass {pass}: unexpected message at {msg.pos.line}:{msg.pos.column}: {text}"
