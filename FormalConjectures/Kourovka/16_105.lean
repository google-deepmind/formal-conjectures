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
# Problem 16.105

by N. S. Chernikov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.105.
-/

@[expose] public section

namespace Kourovka.«16.105»

/--
Is every locally graded group that is a product of two almost polycyclic subgroups itself
almost polycyclic?

Almost polycyclic groups are exactly the almost solvable groups satisfying the maximal condition
on subgroups.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_105 :
    ∀ (G : Type) [Group G], IsLocallyGraded G →
      ∀ A B : Subgroup G, IsAlmostPolycyclic A → IsAlmostPolycyclic B →
        (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
        IsAlmostPolycyclic G := by
  sorry

end Kourovka.«16.105»
