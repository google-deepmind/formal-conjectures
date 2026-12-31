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
# Problem 1.31

by M. I. Kargapolov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 1.31.
-/

@[expose] public section

namespace Kourovka.«1.31»

/--
Is a residually finite group with the maximum condition for subgroups almost polycyclic?

The maximum condition is `WellFoundedGT (Subgroup G)`: every nonempty collection of subgroups
has a maximal element, equivalently, there is no infinite strictly ascending chain of subgroups.
-/
@[category research open, question, AMS 20]
theorem kourovka_1_31 :
    ∀ (G : Type) [Group G], Group.ResiduallyFinite G → WellFoundedGT (Subgroup G) →
      IsAlmostPolycyclic G := by
  sorry

/-- The trivial group is almost polycyclic. -/
@[category test, AMS 20]
theorem isAlmostPolycyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsAlmostPolycyclic G :=
  ⟨⊥, (Subgroup.finiteIndex_bot_iff).2 inferInstance,
    isPolycyclic_of_subsingleton (⊥ : Subgroup G)⟩

end Kourovka.«1.31»
