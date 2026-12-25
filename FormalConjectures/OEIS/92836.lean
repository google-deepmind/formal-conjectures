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
# OEIS A092836: Tribonacci primes

The *Tribonacci sequence* is defined by $T(0) = T(1) = 0$, $T(2) = 1$ and
$T(n) = T(n-1) + T(n-2) + T(n-3)$ for $n \ge 3$. It begins
$0, 0, 1, 1, 2, 4, 7, 13, 24, 44, 81, 149, 274, 504, 927, 1705, \dots$

A *Tribonacci prime* is a Tribonacci number that is prime (`OEIS A092836`). The first few are
$2, 7, 13, 149, \dots$, arising at indices $4, 6, 7, 11, 87, 98, 215, 802, 4202, \dots$
(`OEIS A092835`). As for the Fibonacci primes, it is not known whether there are infinitely many
Tribonacci primes.

*References:*
- [OEIS A092836](https://oeis.org/A092836)
- [OEIS A092835](https://oeis.org/A092835)
- [OEIS A000073](https://oeis.org/A000073)
- [Wolfram MathWorld, Integer Sequence Primes](https://mathworld.wolfram.com/IntegerSequencePrimes.html)
- T. D. Noe and J. V. Post, *Primes in Fibonacci n-step and Lucas n-step Sequences*,
  J. Integer Seq. 8 (2005), Article 05.4.4
-/

@[expose] public section

open Nat

namespace OeisA92836

/-- A *Tribonacci prime* is a prime number that is a Tribonacci number. -/
def IsTribonacciPrime (p : ℕ) : Prop := p.Prime ∧ ∃ n : ℕ, tribonacci n = p

/--
**Tribonacci prime problem.** Are there infinitely many Tribonacci primes?
-/
@[category research open, question, AMS 11]
theorem infinite_tribonacci_primes : {p : ℕ | IsTribonacciPrime p}.Infinite := by
  sorry

/--
The Tribonacci prime problem, phrased in terms of indices: are there infinitely many $n$ such
that $T(n)$ is prime?
-/
@[category research open, question, AMS 11]
theorem infinite_tribonacci_primes.variant : {n : ℕ | (tribonacci n).Prime}.Infinite := by
  sorry

/-! ### Values of the Tribonacci sequence -/

@[category test, AMS 11]
theorem tribonacci_three : tribonacci 3 = 1 := rfl

@[category test, AMS 11]
theorem tribonacci_four : tribonacci 4 = 2 := rfl

@[category test, AMS 11]
theorem tribonacci_six : tribonacci 6 = 7 := rfl

@[category test, AMS 11]
theorem tribonacci_seven : tribonacci 7 = 13 := rfl

@[category test, AMS 11]
theorem tribonacci_eleven : tribonacci 11 = 149 := rfl

/-! ### Small Tribonacci primes and non-examples -/

/-- $T(4) = 2$ is a Tribonacci prime. -/
@[category test, AMS 11]
theorem isTribonacciPrime_two : IsTribonacciPrime 2 := ⟨by norm_num, 4, tribonacci_four⟩

/-- $T(6) = 7$ is a Tribonacci prime. -/
@[category test, AMS 11]
theorem isTribonacciPrime_seven : IsTribonacciPrime 7 := ⟨by norm_num, 6, tribonacci_six⟩

/-- $T(7) = 13$ is a Tribonacci prime. -/
@[category test, AMS 11]
theorem isTribonacciPrime_thirteen : IsTribonacciPrime 13 := ⟨by norm_num, 7, tribonacci_seven⟩

/-- $T(11) = 149$ is a Tribonacci prime. -/
@[category test, AMS 11]
theorem isTribonacciPrime_149 : IsTribonacciPrime 149 := ⟨by norm_num, 11, tribonacci_eleven⟩

/-- $T(5) = 4$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_tribonacci_five : ¬ (tribonacci 5).Prime := by
  rw [show tribonacci 5 = 4 from rfl]; norm_num

/-- $T(8) = 24$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_tribonacci_eight : ¬ (tribonacci 8).Prime := by
  rw [show tribonacci 8 = 24 from rfl]; norm_num

/-- $3$ is prime but not a Tribonacci number: the sequence jumps from $2$ to $4$. -/
@[category test, AMS 11]
theorem not_isTribonacciPrime_three : ¬ IsTribonacciPrime 3 := by
  rintro ⟨-, n, hn⟩
  rcases Nat.lt_or_ge n 5 with h | h
  · interval_cases n <;> revert hn <;> decide
  · have h1 : tribonacci 5 ≤ tribonacci n := tribonacci_mono h
    rw [show tribonacci 5 = 4 from rfl] at h1
    omega

/-- $5$ is prime but not a Tribonacci number: the sequence jumps from $4$ to $7$. -/
@[category test, AMS 11]
theorem not_isTribonacciPrime_five : ¬ IsTribonacciPrime 5 := by
  rintro ⟨-, n, hn⟩
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> revert hn <;> decide
  · have h1 : tribonacci 6 ≤ tribonacci n := tribonacci_mono h
    rw [tribonacci_six] at h1
    omega

/-- The two phrasings of the Tribonacci prime problem are equivalent. -/
@[category test, AMS 11]
theorem indices_infinite_iff_infinite_tribonacci_primes :
    type_of% infinite_tribonacci_primes.variant ↔ type_of% infinite_tribonacci_primes := by
  simp only [Set.infinite_iff_exists_gt]
  constructor
  · intro h a
    obtain ⟨b, hb, hba⟩ := h (a + 6)
    refine ⟨tribonacci b, ⟨hb, b, rfl⟩, ?_⟩
    have h1 := le_tribonacci (n := b) (by omega)
    omega
  · intro h a
    obtain ⟨p, ⟨hp, n, rfl⟩, hpa⟩ := h (tribonacci a)
    refine ⟨n, hp, ?_⟩
    by_contra hle
    have := tribonacci_mono (not_lt.mp hle)
    omega

end OeisA92836
