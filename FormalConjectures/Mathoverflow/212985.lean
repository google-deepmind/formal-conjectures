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
# Mathoverflow 212985: Triangular numbers that are sums of initial primes and non-primes

Is $28$ the only positive integer that is triangular, a sum of the first $n$ primes, and a sum of
the first $n$ non-prime positive integers? Equivalently, is
$\mathrm{A000217} \cap \mathrm{A051349} \cap \mathrm{A007504} = \{28\}$?

The displayed set notation in the question restricts the number of summands to be prime or
non-prime, but the question identifies the sets with the OEIS sequences, which contain the partial
sums for every number of summands. The OEIS reading is the one for which $28$ lies in the
intersection: $28 = 1 + \dots + 7 = 2 + 3 + 5 + 7 + 11 = 1 + 4 + 6 + 8 + 9$, and the five
non-prime summands are indexed by the prime $5$. The author searched up to $10^{14}$.

*References:*
- [mathoverflow/212985](https://mathoverflow.net/questions/212985).
- [OEIS A051349](https://oeis.org/A051349).
- [OEIS A007504](https://oeis.org/A007504).
-/

@[expose] public section

namespace Mathoverflow212985

/-- The triangular numbers $1 + 2 + \dots + n$ for $n \geq 1$ (OEIS A000217). -/
def triangularNumbers : Set ℕ :=
  {m | ∃ n : ℕ, 0 < n ∧ m = ∑ k ∈ Finset.Icc 1 n, k}

/-- The sums of the first $n$ non-prime positive integers, for $n \geq 1$ (OEIS A051349). The
non-prime positive integers are $1, 4, 6, 8, 9, \dots$ -/
def sumsOfInitialNonprimes : Set ℕ :=
  {m | ∃ s : Finset ℕ, s.Nonempty ∧ (∀ k ∈ s, ¬ k.Prime) ∧
    (∀ k, ¬ k.Prime → k ≤ s.sup id → k ∈ s) ∧ m = ∑ k ∈ s, k}

/-- The sums of the first $n$ primes, for $n \geq 1$ (OEIS A007504). -/
def sumsOfInitialPrimes : Set ℕ :=
  {m | ∃ s : Finset ℕ, s.Nonempty ∧ (∀ p ∈ s, p.Prime) ∧
    (∀ p, p.Prime → p ≤ s.sup id → p ∈ s) ∧ m = ∑ p ∈ s, p}

/-- Is $28$ the only positive integer that is triangular, a sum of the first $n$ non-prime positive
integers, and a sum of the first $n$ primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_212985 :
    triangularNumbers ∩ sumsOfInitialNonprimes ∩ sumsOfInitialPrimes = {28} := by
  sorry

end Mathoverflow212985
