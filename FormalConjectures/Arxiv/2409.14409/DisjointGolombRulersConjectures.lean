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
# Conjectures on disjoint Golomb rulers

Let $H(I,J)$ be the least $n$ such that $\{1,\ldots,n\}$ contains $I$ pairwise disjoint
Golomb rulers with $J$ marks each. Xu, Xiu, Fan and Liang propose several conjectures on
these numbers. A family is regular when $H(I,J) = IJ$.

*Reference:* [Some constructive results on Disjoint Golomb Rulers](https://arxiv.org/abs/2409.14409)

**Some constructive results on Disjoint Golomb Rulers**
by *Xiaodong Xu, Baoxin Xiu, Changjun Fan, Meilian Liang*
-/

@[expose] public section

namespace Arxiv.«2409.14409»

/-- A family of $I$ disjoint $J$-mark Golomb rulers contained in the finite set $A$. -/
def IsDGRFamily (I J : ℕ) (A : Finset ℕ) (R : Finset (Finset ℕ)) : Prop :=
  R.card = I ∧
    (∀ r ∈ R, r ⊆ A ∧ r.card = J ∧ IsSidon (r : Set ℕ)) ∧
    ∀ r ∈ R, ∀ s ∈ R, r ≠ s → Disjoint r s

/-- The set $A$ contains $I$ disjoint $J$-mark Golomb rulers. -/
def HasDGRIn (I J : ℕ) (A : Finset ℕ) : Prop :=
  ∃ R : Finset (Finset ℕ), IsDGRFamily I J A R

/-- $N = H(I,J)$: the interval $\{1,\ldots,N\}$ is the smallest positive interval that
contains $I$ disjoint $J$-mark Golomb rulers. -/
def IsLeastDGRScope (I J N : ℕ) : Prop :=
  0 < N ∧ HasDGRIn I J (Finset.Icc 1 N) ∧
    ∀ M : ℕ, 0 < M → M < N → ¬ HasDGRIn I J (Finset.Icc 1 M)

/-- **Conjecture 2.** $H(I+1,J) \le H(I,J) + J$ for $I \ge 1$ and $J \ge 3$. -/
@[category research open, AMS 5 11]
theorem H_succ_le (I J N M : ℕ) (hI : 1 ≤ I) (hJ : 3 ≤ J)
    (hN : IsLeastDGRScope I J N) (hM : IsLeastDGRScope (I + 1) J M) :
    M ≤ N + J := by
  sorry

/-- **Conjecture 3.** If $H(I_0,J) = I_0 J$, then $H(I,J) = IJ$ for every $I > I_0$. -/
@[category research open, AMS 5 11]
theorem regular_of_regular (I₀ J I : ℕ) (h₀ : IsLeastDGRScope I₀ J (I₀ * J)) (hI : I₀ < I) :
    IsLeastDGRScope I J (I * J) := by
  sorry

/-- **Conjecture 5.** $H(I, I+2) = I(I+2)$ for every $I \ge 4$. The paper notes that it holds
for $I \in \{4,5,6,7\}$. -/
@[category research open, AMS 5 11]
theorem H_eq_mul_add_two (I : ℕ) (hI : 4 ≤ I) :
    IsLeastDGRScope I (I + 2) (I * (I + 2)) := by
  sorry

end Arxiv.«2409.14409»
