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

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 1.31.

Every virtually polycyclic group is residually finite and satisfies the maximal condition
on subgroups (equivalently, every subgroup is finitely generated). Problem 1.31 asks whether
the converse holds.
-/

@[expose] public section

namespace Kourovka.«1.31»

/-- A group `G` satisfies the maximal condition on subgroups if every subgroup of `G` is
finitely generated. -/
def IsNoetherianGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG

/-- A group `G` is polycyclic if it admits a finite subnormal series
$\{1\} = G_0 \trianglelefteq G_1 \trianglelefteq \dots \trianglelefteq G_n = G$
with cyclic factors $G_{i+1} / G_i$. -/
def IsPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (s : Fin (n + 1) → Subgroup G),
    s 0 = ⊥ ∧
    s (Fin.last n) = ⊤ ∧
    ∀ i : Fin n,
      s i.castSucc ≤ s i.succ ∧
      ∃ (_ : ((s i.castSucc).subgroupOf (s i.succ)).Normal),
        IsCyclic ((s i.succ) ⧸ (s i.castSucc).subgroupOf (s i.succ))

/-- A group `G` is virtually polycyclic (almost polycyclic) if it has a polycyclic subgroup
of finite index. -/
def IsVirtuallyPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclic H

/--
Is every residually finite group with the maximal condition for subgroups almost polycyclic?
-/
@[category research open, question, AMS 20]
theorem kourovka_1_31 :
    ∀ (G : Type) (_ : Group G),
      Group.ResiduallyFinite G → IsNoetherianGroup G → IsVirtuallyPolycyclic G := by
  sorry

/-- Every subsingleton group is polycyclic (via the length-0 series $\bot = \top$). -/
@[category API, AMS 20]
theorem isPolycyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsPolycyclic G := by
  refine ⟨0, fun _ => ⊥, rfl, ?_, fun i => Fin.elim0 i⟩
  ext x
  simp [Subsingleton.elim x 1]

/-- Base case: every finite group is residually finite, Noetherian, and virtually polycyclic. -/
@[category test, AMS 20]
theorem finite_group_satisfies_kourovka_1_31 (G : Type) [Group G] [Finite G] :
    IsNoetherianGroup G ∧ IsVirtuallyPolycyclic G := by
  refine ⟨fun H => ⟨(Set.toFinite (Set.univ : Set H)).toFinset, by simp⟩,
    ⊥, ?_, isPolycyclic_of_subsingleton (⊥ : Subgroup G)⟩
  constructor
  rw [Subgroup.index_bot]
  exact Nat.card_pos.ne'

end Kourovka.«1.31»
