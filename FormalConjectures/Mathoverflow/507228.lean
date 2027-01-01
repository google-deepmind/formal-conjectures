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
# Mathoverflow 507228: Sums of integers whose least common multiple is a consecutive product

For a positive integer $k$, let $S(k)$ be the set of sums $x_1+\cdots+x_k$ of positive
integers whose least common multiple is a product of $k$ consecutive integers.
Zhi-Wei Sun asked whether, for every $k>2$, every integer $n\ge 2^k-2$ belongs to $S(k)$,
and whether $S(k)$ is exactly the set of all integers greater than or equal to some positive
integer $N(k)$. He conjectured that both answers are affirmative.

The least common multiple is positive, so only positive products of consecutive integers
matter. Replacing a sequence of positive consecutive integers by their negatives preserves
the absolute value of the product. Thus it suffices to consider products starting at a
positive integer.

*References:*
- [mathoverflow/507228](https://mathoverflow.net/questions/507228).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow507228

/-- The set of sums of $k$ positive integers whose least common multiple is a product of
$k$ consecutive integers. -/
def S (k : ℕ) : Set ℕ :=
  {n | ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
    (∃ t : ℕ, 0 < t ∧ Finset.univ.lcm x = ∏ j ∈ Finset.range k, (t + j)) ∧
    ∑ i, x i = n}

/-- For every $k>2$, does $S(k)$ contain every integer $n\ge 2^k-2$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_507228 :
    ∀ k : ℕ, 2 < k → ∀ n : ℕ, 2 ^ k - 2 ≤ n → n ∈ S k := by
  sorry

/-- For every $k>2$, is $S(k)$ exactly the set of integers at least $N$ for some
positive integer $N$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_507228.variants.final_segment :
    ∀ k : ℕ, 2 < k → ∃ N : ℕ, 0 < N ∧ S k = {n : ℕ | N ≤ n} := by
  sorry

/-- For every $k>2$, is every sufficiently large integer a sum of $k$ positive integers
whose product is a product of $k$ consecutive integers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_507228.variants.product :
    ∀ k : ℕ, 2 < k → ∃ M : ℕ, 0 < M ∧
      ∀ n : ℕ, M ≤ n →
        ∃ x : Fin k → ℕ, (∀ i, 0 < x i) ∧
          (∃ t : ℕ, 0 < t ∧ ∏ i, x i = ∏ j ∈ Finset.range k, (t + j)) ∧
          ∑ i, x i = n := by
  sorry

end Mathoverflow507228
