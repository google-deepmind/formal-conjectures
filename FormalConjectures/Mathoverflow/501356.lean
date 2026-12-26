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
# Mathoverflow 501356: Sums of primes with square indices

Let $p_m$ denote the $m$th prime, with $p_1=2$. Zhi-Wei Sun considered the sparse set
$\{p_{n^2} : n\ge1\}$ and conjectured additive representations of all sufficiently large even
and odd integers by elements of this set. He verified the conjectures below for $n\le250000$.

*References:*
- [mathoverflow/501356](https://mathoverflow.net/questions/501356).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow501356

/-- The prime $p_{n^2}$, where the primes are indexed starting at $p_1=2$. This is used only
for positive $n$. -/
noncomputable def squareIndexedPrime (n : ℕ) : ℕ :=
  Nat.nth Nat.Prime (n ^ 2 - 1)

/-- For every $n>3286$, $2n$ is a sum of four primes with positive square indices, and for every
$n>3200$, $2n+1=p_{i^2}+p_{j^2}+p_{k^2}+2p_{m^2}$ for positive integers
$i\ge j\ge k\ge m$. -/
@[category research open, AMS 11]
theorem mathoverflow_501356 :
    (∀ n : ℕ, 3286 < n →
      ∃ i j k m : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < m ∧
        2 * n = squareIndexedPrime i + squareIndexedPrime j +
          squareIndexedPrime k + squareIndexedPrime m) ∧
    (∀ n : ℕ, 3200 < n →
      ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
        2 * n + 1 = squareIndexedPrime i + squareIndexedPrime j +
          squareIndexedPrime k + 2 * squareIndexedPrime m) := by
  sorry

/-- Is every sufficiently large even number a sum of four primes with positive square indices,
and every sufficiently large odd number a sum of five such primes, two of which are equal? -/
@[category research open, question, AMS 11]
theorem mathoverflow_501356.variants.asymptotic :
    ∃ N : ℕ,
      (∀ n : ℕ, N < n →
        ∃ i j k m : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < m ∧
          2 * n = squareIndexedPrime i + squareIndexedPrime j +
            squareIndexedPrime k + squareIndexedPrime m) ∧
      (∀ n : ℕ, N < n →
        ∃ i j k m : ℕ, 0 < i ∧ 0 < j ∧ 0 < k ∧ 0 < m ∧
          2 * n + 1 = squareIndexedPrime i + squareIndexedPrime j +
            squareIndexedPrime k + 2 * squareIndexedPrime m) := by
  sorry

end Mathoverflow501356
