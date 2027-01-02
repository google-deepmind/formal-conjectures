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
# Problem 14.97

by N. S. Chernikov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 14.97.
-/

@[expose] public section

namespace Kourovka.«14.97»

open scoped Pointwise

/-- A group is *locally soluble* if every finitely generated subgroup is soluble. -/
def IsLocallySoluble (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsSolvable H

/-- A group is a periodic $\{p, q\}$-group if the order of every element is of the form
$p^i q^j$. -/
def IsPeriodicPQGroup (p q : ℕ) (G : Type*) [Group G] : Prop :=
  ∀ g : G, ∃ i j : ℕ, orderOf g = p ^ i * q ^ j

/--
Is it true that for any two different prime numbers $p$ and $q$ there exists a non-primary
periodic locally soluble $\{p, q\}$-group that can be represented as the product of two of its
$p$-subgroups?

A group is primary if it is an $r$-group for some prime $r$. The product $G = AB$ means that every
element of $G$ is a product $ab$ with $a \in A$ and $b \in B$.
-/
@[category research open, question, AMS 20]
theorem kourovka_14_97 :
    ∀ p q : ℕ, p.Prime → q.Prime → p ≠ q →
      ∃ (G : Type) (_ : Group G), IsMulTorsion G ∧ IsLocallySoluble G ∧
        IsPeriodicPQGroup p q G ∧ (∀ r : ℕ, r.Prime → ¬ IsPGroup r G) ∧
        ∃ A B : Subgroup G, IsPGroup p A ∧ IsPGroup p B ∧
          (A : Set G) * (B : Set G) = Set.univ := by
  sorry

/-- Every soluble group is locally soluble. -/
@[category test, AMS 20]
theorem isLocallySoluble_of_isSolvable (G : Type*) [Group G] [Group.IsSolvable G] :
    IsLocallySoluble G := by
  intro H _
  infer_instance

end Kourovka.«14.97»
