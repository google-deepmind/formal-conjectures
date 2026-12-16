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
# Infinitely many composite Mersenne numbers with prime exponent

A Mersenne number is $M_n = 2^n - 1$. If $M_n$ is prime then $n$ is prime, so the interesting
exponents are primes. It is not known whether infinitely many $M_p$ with $p$ prime are composite.
This would follow from widely believed conjectures, for example from the infinitude of Sophie
Germain primes $p > 3$ congruent to $3 \pmod 4$: for such a prime, the prime $2p + 1$ divides
$M_p$ and $M_p$ is composite.

The file `Wikipedia/Mersenne.lean` states that there are infinitely many Mersenne primes. This
file states the separate question about composite values; both statements may be true.

*References:*
- [Wikipedia: Mersenne prime](https://en.wikipedia.org/wiki/Mersenne_prime)
-/

@[expose] public section

namespace CompositeMersenneNumbers

/--
Are there infinitely many primes $p$ such that $M_p = 2^p - 1$ is composite?
-/
@[category research open, question, AMS 11]
theorem infinitely_many_composite_mersenne_prime_exponent :
    {p : ℕ | p.Prime ∧ ¬ (mersenne p).Prime}.Infinite := by
  sorry

/-- Sanity check: $M_{11} = 2047 = 23 \cdot 89$ is composite. -/
@[category test, AMS 11]
theorem not_prime_mersenne_eleven : ¬ (mersenne 11).Prime := by
  norm_num [mersenne, Nat.prime_def_lt]
  exact ⟨23, by norm_num, by norm_num, by norm_num⟩

end CompositeMersenneNumbers
