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
# Linearity of boundedly generated residually finite groups

Kourovka Notebook Problem 20.77 asks whether every boundedly generated residually finite group
is linear over a field of characteristic zero. A group is boundedly generated if it is the
product of finitely many cyclic subgroups. A group is linear over a field $K$ if it embeds in
$\operatorname{GL}_n(K)$ for some $n$.

Pyber and Segal proved the statement for groups that are residually finite-soluble. They also
proved that every infinite residually finite boundedly generated group has an infinite linear
image in characteristic zero. The general question remains open. The December 2026 Kourovka
Notebook lists Problem 20.77 with no solution comment.

*References:*
- [PS07] L. Pyber and D. Segal, *Finitely generated groups with polynomial index growth*,
  J. Reine Angew. Math. 612 (2007), 173--211.
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.77.
-/

@[expose] public section

namespace BoundedlyGeneratedResiduallyFiniteLinear

/-- The product $g_1^{k_1}\cdots g_r^{k_r}$. Lists of unequal length contribute the identity. -/
def powProduct {G : Type*} [Group G] : List G → List ℤ → G
  | g :: gs, k :: ks => g ^ k * powProduct gs ks
  | _, _ => 1

/--
A group is boundedly generated if it is the product of finitely many cyclic subgroups.
-/
def IsBoundedlyGenerated (G : Type*) [Group G] : Prop :=
  ∃ gens : List G, ∀ x : G, ∃ exps : List ℤ,
    exps.length = gens.length ∧ x = powProduct gens exps

/--
A group is linear over a field of characteristic zero if it embeds in $\operatorname{GL}_n(K)$
for some field $K$ of characteristic zero and some natural number $n$.
-/
def IsLinearCharZero (G : Type*) [Group G] : Prop :=
  ∃ (K : Type) (_ : Field K) (_ : CharZero K) (n : ℕ),
    ∃ ρ : G →* Matrix.GeneralLinearGroup (Fin n) K, Function.Injective ρ

/-- Every cyclic group is boundedly generated. -/
@[category test, AMS 20]
theorem isBoundedlyGenerated_of_isCyclic (G : Type*) [Group G] [IsCyclic G] :
    IsBoundedlyGenerated G := by
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := G)
  refine ⟨[g], fun x => ?_⟩
  obtain ⟨k, hk⟩ := hg x
  exact ⟨[k], rfl, by simp [powProduct, hk]⟩

/-- Every finite group is residually finite. -/
@[category test, AMS 20]
theorem residuallyFinite_of_finite (G : Type*) [Group G] [Finite G] :
    Group.ResiduallyFinite G :=
  inferInstance

/-- Every general linear group over $\mathbb{Q}$ is linear over a field of characteristic zero. -/
@[category test, AMS 20]
theorem isLinearCharZero_generalLinearGroup (n : ℕ) :
    IsLinearCharZero (Matrix.GeneralLinearGroup (Fin n) ℚ) :=
  ⟨ℚ, inferInstance, inferInstance, n, MonoidHom.id _, fun _ _ h => h⟩

/-- The trivial group is boundedly generated. -/
@[category test, AMS 20]
theorem isBoundedlyGenerated_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsBoundedlyGenerated G :=
  ⟨[], fun _ => ⟨[], rfl, Subsingleton.elim _ _⟩⟩

/-- The infinite cyclic group is boundedly generated. -/
@[category test, AMS 20]
theorem isBoundedlyGenerated_multiplicative_int :
    IsBoundedlyGenerated (Multiplicative ℤ) :=
  isBoundedlyGenerated_of_isCyclic _

/--
Kourovka Notebook Problem 20.77. Is every boundedly generated residually finite group linear
over a field of characteristic zero?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_77 :
    ∀ (G : Type) [Group G], IsBoundedlyGenerated G → Group.ResiduallyFinite G →
      IsLinearCharZero G := by
  sorry

end BoundedlyGeneratedResiduallyFiniteLinear
