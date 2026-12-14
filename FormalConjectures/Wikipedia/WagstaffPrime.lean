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
# Infinitely many Wagstaff primes

A Wagstaff prime is a prime of the form $(2^p + 1) / 3$ where $p$ is an odd prime. Wagstaff primes
appear in the New Mersenne conjecture, which is stated in `Wikipedia/Mersenne.lean`. The
Wikipedia article says that Wagstaff primes have applications in cryptography.

The Wikipedia article on Wagstaff primes states a more general conjecture: for a base $b \ge 2$
that does not admit an algebraic factorization, infinitely many odd primes $n$ make
$(b^n + 1)/(b + 1)$ prime. For $b = 2$ this is the infinitude of Wagstaff primes. Wikipedia's list of unsolved problems in
mathematics poses "Are there infinitely many Wagstaff primes?" as open.

*References:*
- [Wikipedia: Wagstaff prime](https://en.wikipedia.org/wiki/Wagstaff_prime)
- [Wikipedia: List of unsolved problems in mathematics](https://en.wikipedia.org/wiki/List_of_unsolved_problems_in_mathematics#Prime_numbers)
-/

@[expose] public section

namespace WagstaffPrime

/--
Are there infinitely many odd primes $p$ such that $(2^p + 1) / 3$ is prime?
-/
@[category research open, question, AMS 11]
theorem infinitely_many_wagstaff_primes :
    {p : ℕ | p.Prime ∧ Odd p ∧ ((2 ^ p + 1) / 3).Prime}.Infinite := by
  sorry

/-- Sanity check: $(2^3 + 1) / 3 = 3$ is prime, so $p = 3$ gives a Wagstaff prime. -/
@[category test, AMS 11]
theorem wagstaff_three : ((2 ^ 3 + 1) / 3).Prime := by decide

/-- Sanity check: $(2^9 + 1) / 3 = 171 = 9 \cdot 19$ is composite, although $9$ is odd. -/
@[category test, AMS 11]
theorem not_wagstaff_nine : ¬ ((2 ^ 9 + 1) / 3).Prime := by
  norm_num [Nat.prime_def_lt]

end WagstaffPrime
