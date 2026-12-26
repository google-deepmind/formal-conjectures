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
# Mathoverflow 501247

Let $p_n$ denote the $n$th prime, with $p_1=2$. Zhi-Wei Sun conjectures that
$$\{p_{2^m+1}-p_{2^m}:m\in\mathbb{Z}^+\}=\{2n:n\in\mathbb{Z}^+\}.$$
In other words, every positive even integer occurs as the gap between consecutive primes at an
index that is a power of $2$. A stronger conjecture is that every positive even integer occurs
for infinitely many such indices.

*References:*
- [mathoverflow/501247](https://mathoverflow.net/questions/501247), asked by user
  [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow501247

/-- The gap between the primes with indices $2^m$ and $2^m+1$, where the primes are indexed
starting at $1$. Mathlib's `Nat.nth Nat.Prime` is indexed starting at $0$. -/
noncomputable def gap (m : ℕ) : ℕ :=
  Nat.nth Nat.Prime (2 ^ m) - Nat.nth Nat.Prime (2 ^ m - 1)

/-- Every positive even integer is equal to $p_{2^m+1}-p_{2^m}$ for some positive integer $m$. -/
@[category research open, AMS 11]
theorem mathoverflow_501247 :
    {g : ℕ | ∃ m : ℕ, 0 < m ∧ gap m = g} = {g : ℕ | ∃ n : ℕ, 0 < n ∧ g = 2 * n} := by
  sorry

/-- Every positive even integer occurs as $p_{2^m+1}-p_{2^m}$ for infinitely many positive
integers $m$. -/
@[category research open, AMS 11]
theorem mathoverflow_501247.variants.infinite (n : ℕ) (hn : 0 < n) :
    {m : ℕ | 0 < m ∧ gap m = 2 * n}.Infinite := by
  sorry

/-- For $m=1$, the gap is $p_3-p_2=5-3=2$. -/
@[category test, AMS 11]
theorem mathoverflow_501247.test_one : gap 1 = 2 := by
  have h1 : Nat.nth Nat.Prime 1 = 3 := by
    have : Nat.count Nat.Prime 3 = 1 := by decide
    rw [← this, Nat.nth_count (by norm_num)]
  have h2 : Nat.nth Nat.Prime 2 = 5 := by
    have : Nat.count Nat.Prime 5 = 2 := by decide
    rw [← this, Nat.nth_count (by norm_num)]
  norm_num [gap, h1, h2]

end Mathoverflow501247
