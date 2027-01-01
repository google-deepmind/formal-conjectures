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
# OEIS A110875

A gap in the range of $\sigma$ (the sum of divisors) is a maximal run of consecutive positive
integers that are not values of $\sigma$. It is conjectured that for every $n \geq 1$ there is a
gap of length exactly $n$.

*References:*
- [OEIS A110875](https://oeis.org/A110875)
-/

@[expose] public section

namespace OeisA110875

/-- Predicate checking if $m$ is in the image of the sum-of-divisors function $\sigma(k)$. -/
def IsSigma (m : ℕ) : Prop := ∃ k, 1 ≤ k ∧ (Finset.sum (Nat.divisors k) id) = m

/-- 
Conjecture: For every $n \geq 1$, there exists a starting integer $j$ such that the sequence 
of integers from $j$ to $j + n - 1$ contains no values in the image of the $\sigma$ function, 
while $j+n$ is in the image, and $j-1$ is in the image (if $j > 1$). 
This implies that gaps of every length exist in the image of $\sigma$.
-/
@[category research open, AMS 11]
theorem conjecture_existence_of_gap_of_length_n :
    ∀ n : ℕ, 1 ≤ n → ∃ j : ℕ, 1 ≤ j ∧ 
      (∀ i : ℕ, j ≤ i → i ≤ j + n - 1 → ¬ IsSigma i) ∧ 
      (j = 1 ∨ IsSigma (j - 1)) ∧ IsSigma (j + n) := by
  sorry

end OeisA110875
