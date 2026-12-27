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

/-!
# Problem 17.11

by A. Abdollahi

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.11.
- A. Abdollahi, *Engel elements in groups*, [arXiv:1002.0309](https://arxiv.org/abs/1002.0309).
-/

@[expose] public section

open Group

namespace Kourovka.«17.11»

/--
Is there a group containing a left $3$-Engel element which does not belong to the
Hirsch–Plotkin radical?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_11 :
    ∃ (G : Type) (_ : Group G) (x : G),
      IsLeftNEngel 3 x ∧ x ∉ hirschPlotkinRadical G := by
  sorry

/-- Every normal locally nilpotent subgroup is contained in the Hirsch–Plotkin radical. -/
@[category test, AMS 20]
theorem le_hirschPlotkinRadical {G : Type*} [Group G] (N : Subgroup G)
    (hN : N.Normal) (h : IsLocallyNilpotent N) : N ≤ hirschPlotkinRadical G :=
  le_sSup ⟨hN, h⟩

end Kourovka.«17.11»
