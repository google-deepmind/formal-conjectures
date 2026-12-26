/-
Copyright 2025 The Formal Conjectures Authors.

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
# Twin prime conjecture

*References:*
- [Landau Problems Wikipedia Page](https://en.wikipedia.org/wiki/Landau%27s_problems#Twin_prime_conjecture)
- [Twin Primes Conjecture Wikipedia Page](https://en.wikipedia.org/wiki/Twin_prime#Twin_prime_conjecture)
-/

@[expose] public section


namespace TwinPrimes

/--
Are there infinitely many primes p such that p + 2 is prime?
-/
@[category research open, question, AMS 11]
theorem twin_primes :
    {p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite := by
  sorry

/--
Chen's Theorem II (Chen 1973): for a positive even $h$, infinitely many primes $p$ have $p + h$
prime or a product of two primes. This is the case $h = 2$.

[Ch73] Chen, J.-R., "On the representation of a larger even integer as the sum of a prime and
the product of at most two primes", Sci. Sinica 16 (1973).
-/
@[category research solved, AMS 11]
theorem twin_primes.variants.chen :
    {p : ℕ | Prime p ∧ (Prime (p + 2) ∨ ∃ q r : ℕ, Prime q ∧ Prime r ∧ p + 2 = q * r)}.Infinite := by
  sorry

/--
Polymath8b (2014): infinitely many primes have the next prime within 246, i.e.
$\liminf_{n \to \infty} (p_{n+1} - p_n) \le 246$. Maynard's earlier bound by the same method was 600.

[Ma15] Maynard, J., "Small gaps between primes", Ann. of Math. 181 (2015), 383-413.
[Po14] Polymath, D.H.J., "Variants of the Selberg sieve, and bounded intervals containing many
primes", Res. Math. Sci. 1 (2014).
-/
@[category research solved, AMS 11]
theorem twin_primes.variants.bounded_gaps :
    {p : ℕ | Prime p ∧ ∃ q : ℕ, Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite := by
  sorry

/-- Twin primes satisfy the prime alternative in Chen's theorem for $h = 2$. -/
@[category test, AMS 11]
theorem twin_primes.test.chen
    (h : {p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite) :
    {p : ℕ | Prime p ∧ (Prime (p + 2) ∨ ∃ q r : ℕ, Prime q ∧ Prime r ∧ p + 2 = q * r)}.Infinite := by
  apply h.mono
  intro p hp
  exact ⟨hp.1, Or.inl hp.2⟩

/-- The upper twin prime witnesses the bounded-gap statement with bound $246$. -/
@[category test, AMS 11]
theorem twin_primes.test.bounded_gaps
    (h : {p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite) :
    {p : ℕ | Prime p ∧ ∃ q : ℕ, Prime q ∧ p < q ∧ q ≤ p + 246}.Infinite := by
  apply h.mono
  intro p hp
  exact ⟨hp.1, p + 2, hp.2, by omega, by omega⟩

end TwinPrimes
