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
# Problem 7.49

by V. I. Trofimov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 7.49.
-/

@[expose] public section

namespace Kourovka.«7.49»

open GromovPolynomialGrowth

/-- $N$ is a minimal normal subgroup of $G$: a nontrivial normal subgroup containing no
nontrivial normal subgroup of $G$ other than itself. -/
def IsMinimalNormal {G : Type*} [Group G] (N : Subgroup G) : Prop :=
  N.Normal ∧ N ≠ ⊥ ∧
    ∀ K : Subgroup G, K.Normal → K ≤ N → K = ⊥ ∨ K = N

/-- The number of elements of $N$ in the ball of radius $n$ with respect to the generating set
$S$ of the ambient group. -/
noncomputable def subgroupGrowth {G : Type*} [Group G] (N : Subgroup G) (S : Set G)
    (n : ℕ) : ℕ :=
  ((N : Set G) ∩ CayleyBall S n).ncard

/--
Let $G$ be a finitely generated group, and $N$ a minimal normal subgroup of $G$ which is an
elementary abelian $p$-group. Is it true that either $N$ is finite or the growth function for the
elements of $N$ with respect to a finite generating set of $G$ is bounded below by an exponential
function?

The length of an element is measured in the ambient group $G$. The existence of an exponential
lower bound does not depend on the choice of finite generating set.
-/
@[category research open, question, AMS 20]
theorem kourovka_7_49 :
    ∀ (G : Type) [Group G], Group.FG G →
      ∀ (p : ℕ), p.Prime →
        ∀ N : Subgroup G, IsMinimalNormal N →
          (∀ x ∈ N, ∀ y ∈ N, x * y = y * x) → (∀ x ∈ N, x ^ p = 1) →
            Finite N ∨
              ∀ S : Set G, S.Finite → Subgroup.closure S = ⊤ →
                ∃ c : ℝ, 1 < c ∧ ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
                  c ^ n ≤ (subgroupGrowth N S n : ℝ) := by
  sorry

/-- The subgroup growth function is bounded by the growth function of the ambient group. -/
@[category test, AMS 20]
theorem subgroupGrowth_le {G : Type*} [Group G] (N : Subgroup G) {S : Set G}
    (hS : S.Finite) (n : ℕ) : subgroupGrowth N S n ≤ GrowthFunction S n := by
  exact Set.ncard_le_ncard Set.inter_subset_right (cayleyBall_finite hS n)

end Kourovka.«7.49»
