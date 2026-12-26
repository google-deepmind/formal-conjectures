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
# Problem 18.2

by B. Amberg

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.2.
-/

@[expose] public section

namespace Kourovka.«18.2»

/-- A group is a *Prüfer $p$-group* (quasicyclic $p$-group) if it is the union of an ascending
chain of cyclic subgroups of orders $p^0, p^1, p^2, \ldots$. -/
def IsPruferGroup (p : ℕ) (P : Type) [Group P] : Prop :=
  p.Prime ∧ ∃ C : ℕ → Subgroup P,
    (∀ n, C n ≤ C (n + 1)) ∧
    (∀ n, IsCyclic (C n) ∧ Nat.card (C n) = p ^ n) ∧
    ∀ x : P, ∃ n, x ∈ C n

/-- A group is a *direct product of finitely many Prüfer groups* if it is isomorphic to a
finite product $\prod_i P_i$ in which each $P_i$ is a Prüfer $p_i$-group for some prime $p_i$. -/
def IsFiniteProductOfPruferGroups (H : Type) [Group H] : Prop :=
  ∃ (n : ℕ) (P : Fin n → Type) (_ : ∀ i, Group (P i)),
    (∀ i, ∃ p, IsPruferGroup p (P i)) ∧ Nonempty (H ≃* ((i : Fin n) → P i))

/-- A group is a *Chernikov group* if it has a subgroup of finite index that is a direct
product of finitely many Prüfer groups. -/
def IsChernikov (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsFiniteProductOfPruferGroups H

/-- A group *has an abelian subgroup of index at most $2$* if some abelian subgroup has finite
index at most $2$. (Mathlib's `Subgroup.index` is $0$ for infinite index.) -/
def HasAbelianSubgroupIndexLETwo (G : Type) [Group G] : Prop :=
  ∃ B : Subgroup G, (∀ x ∈ B, ∀ y ∈ B, x * y = y * x) ∧ B.index ≠ 0 ∧ B.index ≤ 2

/--
Let the group $G = AB$ be the product of two Chernikov subgroups $A$ and $B$ each of which has
an abelian subgroup of index at most $2$. Is $G$ soluble?

Here $G = AB$ means that every element of $G$ is a product $ab$ with $a \in A$ and $b \in B$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_2 :
    ∀ (G : Type) (_ : Group G) (A B : Subgroup G),
      (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
      IsChernikov A → IsChernikov B →
      HasAbelianSubgroupIndexLETwo A → HasAbelianSubgroupIndexLETwo B →
      Group.IsSolvable G := by
  sorry

end Kourovka.«18.2»
