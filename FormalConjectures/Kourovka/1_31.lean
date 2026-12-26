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

/-- A group is *polycyclic* if it has a finite subnormal series with cyclic factors. -/
def IsPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (H : Fin (n + 1) → Subgroup G),
    H 0 = ⊤ ∧
      H (Fin.last n) = ⊥ ∧
        ∀ i : Fin n,
          ∃ _hle : H i.succ ≤ H i.castSucc,
            ∃ _hN : ((H i.succ).subgroupOf (H i.castSucc)).Normal,
              IsCyclic (H i.castSucc ⧸ (H i.succ).subgroupOf (H i.castSucc))

/-- The trivial group is polycyclic, via the empty series. -/
@[category test, AMS 20]
theorem isPolycyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsPolycyclic G := by
  refine ⟨0, fun _ => ⊤, rfl, ?_, ?_⟩
  · exact Subsingleton.elim _ _
  · intro i
    exact Fin.elim0 i

/-- A group is *almost polycyclic* if it has a polycyclic subgroup of finite index. -/
def IsAlmostPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclic H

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
