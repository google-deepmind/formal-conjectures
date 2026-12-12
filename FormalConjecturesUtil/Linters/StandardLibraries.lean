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

public meta import Lean.Elab.Command

/-!
# Standard dependency libraries

This environment extension stores the library roots discovered from Mathlib's import graph
by `FormalConjecturesUtil.Linters.ImportLinter`.
-/

public meta section

open Lean

namespace ImportLinter

/-- Library roots in Mathlib's transitive import graph. The entries are populated by
`ImportLinter` and retained across imports, independently of downstream dependencies. -/
initialize standardLibraries : SimplePersistentEnvExtension Name NameSet ←
  registerSimplePersistentEnvExtension {
    addEntryFn := fun libraries library => libraries.insert library
    addImportedFn := fun entries => entries.foldl (init := {}) fun libraries moduleEntries =>
      moduleEntries.foldl (init := libraries) fun libraries library => libraries.insert library
  }

end ImportLinter
