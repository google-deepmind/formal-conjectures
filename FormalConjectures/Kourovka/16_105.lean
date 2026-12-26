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

/-- A group is *locally graded* if every nontrivial finitely generated subgroup has a proper
normal subgroup of finite index, that is, a nontrivial finite quotient. -/
def IsLocallyGraded (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → H ≠ ⊥ →
    ∃ N : Subgroup H, N.Normal ∧ N.FiniteIndex ∧ N ≠ ⊤

/-- A group is *polycyclic* if it has a finite series of subgroups
$1 = S_0 \le S_1 \le \cdots \le S_n = G$ such that each $S_i$ is normal in $S_{i+1}$ and
the quotient $S_{i+1}/S_i$ is cyclic. -/
def IsPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ (n : ℕ) (S : Fin (n + 1) → Subgroup G),
    S 0 = ⊥ ∧ S (Fin.last n) = ⊤ ∧
    ∀ i : Fin n, S i.castSucc ≤ S i.succ ∧
      ∃ hN : ((S i.castSucc).subgroupOf (S i.succ)).Normal,
        haveI := hN
        IsCyclic ((S i.succ) ⧸ (S i.castSucc).subgroupOf (S i.succ))

/-- A group is *almost polycyclic* if it has a polycyclic subgroup of finite index. -/
def IsAlmostPolycyclic (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsPolycyclic H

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

/-- Every trivial group is polycyclic. -/
@[category test, AMS 20]
theorem isPolycyclic_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsPolycyclic G := by
  refine ⟨0, fun _ => ⊥, rfl, ?_, ?_⟩
  · exact Subsingleton.elim _ _
  · intro i
    exact Fin.elim0 i

end Kourovka.«16.105»
