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
# Problem 14.83

by A. I. Sozutov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.83.
-/

@[expose] public section

namespace Kourovka.«14.83»

/-- A group is a *Prüfer $p$-group* (quasicyclic $p$-group) if it is the union of an ascending
chain of cyclic subgroups of orders $p^0, p^1, p^2, \ldots$. -/
def IsPruferGroup (p : ℕ) (P : Type) [Group P] : Prop :=
  p.Prime ∧ ∃ C : ℕ → Subgroup P,
    (∀ n, C n ≤ C (n + 1)) ∧
    (∀ n, IsCyclic (C n) ∧ Nat.card (C n) = p ^ n) ∧
    ∀ x : P, ∃ n, x ∈ C n

/-- A group is a *Chernikov group* if it has a normal subgroup of finite index that is a direct
product of finitely many Prüfer groups. -/
def IsChernikov (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.Normal ∧ H.FiniteIndex ∧
    ∃ (n : ℕ) (P : Fin n → Type) (_ : ∀ i, Group (P i)),
      (∀ i, ∃ p, IsPruferGroup p (P i)) ∧ Nonempty (H ≃* ((i : Fin n) → P i))

/-- A group is *quasi-Chernikov* if it is not a Chernikov group but every proper subgroup is a
Chernikov group. -/
def IsQuasiChernikov (G : Type) [Group G] : Prop :=
  ¬ IsChernikov G ∧ ∀ H : Subgroup G, H ≠ ⊤ → IsChernikov H

/-- An infinite simple group $G$ is a *monster of the third kind* if for all nontrivial elements
$a, b \in G$, at least one of which is not an involution, there are infinitely many $g \in G$ such
that $\langle a, b^g \rangle = G$. Here $b^g = g^{-1} b g$. -/
def IsMonsterOfThirdKind (G : Type) [Group G] : Prop :=
  Infinite G ∧ IsSimpleGroup G ∧
    ∀ a b : G, a ≠ 1 → b ≠ 1 → (orderOf a ≠ 2 ∨ orderOf b ≠ 2) →
      {g : G | Subgroup.closure ({a, g⁻¹ * b * g} : Set G) = ⊤}.Infinite

/--
Is it true that every simple quasi-Chernikov group is a monster of the third kind?
-/
@[category research open, question, AMS 20]
theorem kourovka_14_83 :
    ∀ (G : Type) [Group G], IsSimpleGroup G → IsQuasiChernikov G →
      IsMonsterOfThirdKind G := by
  sorry

/-- Every finite group is a Chernikov group. -/
@[category test, AMS 20]
theorem isChernikov_of_finite (G : Type) [Group G] [Finite G] : IsChernikov G := by
  refine ⟨⊥, inferInstance, inferInstance, 0, fun _ => PUnit.{1}, fun _ => inferInstance,
    fun i => Fin.elim0 i, ?_⟩
  refine ⟨MulEquiv.ofBijective (1 : (⊥ : Subgroup G) →* ((i : Fin 0) → PUnit.{1})) ?_⟩
  constructor
  · intro x y _
    exact Subsingleton.elim _ _
  · intro y
    exact ⟨1, funext fun i => Fin.elim0 i⟩

end Kourovka.«14.83»
