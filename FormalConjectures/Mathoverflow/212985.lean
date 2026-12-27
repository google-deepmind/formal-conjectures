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

Is $28$ the only positive integer that is triangular, a sum of initial primes, and a sum of
initial non-prime positive integers? Equivalently, is
$\mathrm{A000217} \cap \mathrm{A051349} \cap \mathrm{A007504} = \{28\}$?

The displayed set notation in the question restricts the upper summation endpoint $n$: the
non-prime sum ends at a non-prime $n$, and the prime sum ends at a prime $n$. For $28$, these
endpoints are independent:
$28 = \sum_{k=1}^{7} k = \sum_{1\le k\le 9,\ k\notin\mathbb P} k =
\sum_{2\le k\le 11,\ k\in\mathbb P} k$, where $9$ is non-prime and $11$ is prime. Thus both the
displayed sets and the corresponding OEIS sequences contain $28$. The Lean intersection likewise
allows the three sums to have independent lengths. The author searched up to $10^{14}$.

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
  {m | ∃ s : Finset ℕ, s.Nonempty ∧ (∀ k ∈ s, 0 < k ∧ ¬ k.Prime) ∧
    (∀ k, 0 < k → ¬ k.Prime → k ≤ s.sup id → k ∈ s) ∧ m = ∑ k ∈ s, k}

/-- The sums of the first $n$ primes, for $n \geq 1$ (OEIS A007504). -/
def sumsOfInitialPrimes : Set ℕ :=
  {m | ∃ s : Finset ℕ, s.Nonempty ∧ (∀ p ∈ s, p.Prime) ∧
    (∀ p, p.Prime → p ≤ s.sup id → p ∈ s) ∧ m = ∑ p ∈ s, p}

/-- Is $28$ the only positive integer that is triangular, a sum of initial non-prime positive
integers, and a sum of initial primes? -/
@[category research open, question, AMS 11]
theorem mathoverflow_212985 :
    triangularNumbers ∩ sumsOfInitialNonprimes ∩ sumsOfInitialPrimes = {28} := by
  sorry

end Mathoverflow212985
