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

public import FormalConjecturesUtil
public import TauCeti
public import PaperLib

/-!
# Standard imports for Formal Conjectures Frontier

This library contains problem statements that may use dependencies beyond Mathlib,
including [Tau Ceti](https://github.com/TauCetiProject/TauCeti) and
[PaperLib](https://github.com/google-deepmind/formal-papers).
PaperLib's root module is empty. Problem files also import the specific
`TauCeti.*` and `PaperLib.*` modules they need.
-/
