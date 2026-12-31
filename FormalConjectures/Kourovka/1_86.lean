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
# Problem 1.86

by A. L. Shmel'kin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 1.86.
-/

@[expose] public section

namespace Kourovka.«1.86»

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

/-- A group with no nontrivial identities has a finite basis of identities. -/
@[category test, AMS 20]
theorem hasFiniteBasisOfIdentities_of_trivial (G : Type*) [Group G]
    (h : ∀ w ∈ GroupIdentities.identities G, w = 1) : GroupIdentities.HasFiniteBasisOfIdentities G := by
  refine ⟨∅, Set.finite_empty, Set.empty_subset _, ?_⟩
  intro w hw
  rw [h w hw]
  exact Subgroup.one_mem _

/-- Is it true that the identities of every polycyclic group have a finite basis? -/
@[category research open, question, AMS 20]
theorem kourovka_1_86 :
    ∀ (G : Type) [Group G], IsPolycyclic G → GroupIdentities.HasFiniteBasisOfIdentities G := by
  sorry

end Kourovka.«1.86»
