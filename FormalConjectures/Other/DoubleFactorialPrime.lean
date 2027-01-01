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
# Double factorial primes

The *double factorial* $n!!$ is the product of all positive integers up to $n$ that have the
same parity as $n$, with $0!! = 1!! = 1$. For example $8!! = 8 \cdot 6 \cdot 4 \cdot 2 = 384$
and $7!! = 7 \cdot 5 \cdot 3 \cdot 1 = 105$.

A *double factorial prime* is a prime number of the form $n!! - 1$ or $n!! + 1$:
* $n!! - 1$ is prime for $n = 3, 4, 6, 8, 16, 26, 64, 82, 90, 118, 194, 214, 728, \dots$
  (OEIS A007749), giving the primes $2, 7, 47, 383, \dots$ (OEIS A117141).
* $n!! + 1$ is prime for $n = 0, 1, 2, 518, 33416, 37310, 52608, 123998, 220502, \dots$
  (OEIS A080778).

These infinitude questions are the natural double-factorial analogues of the classical open
problem on factorial primes $n! \pm 1$ (see Guy, *Unsolved Problems in Number Theory*,
Problem A2, and Caldwell–Gallot, *Math. Comp.* **71** (2002), 441–448). Like factorial primes,
it remains open whether there are infinitely many primes of the form $n!! - 1$, infinitely many
of the form $n!! + 1$, or infinitely many double factorial primes altogether.

**Provenance.** None of the references below poses these infinitude questions. MathWorld and the
OEIS entries define double factorial primes and list known terms, and Guy and Caldwell–Gallot
treat only the ordinary factorial primes $n! \pm 1$. The three questions formalized here
originate in this contribution, as double-factorial analogues of the factorial prime problem.
The main question asks whether there are infinitely many double factorial primes of either sign.
The two sign-specific questions, whether infinitely many $n$ have $n!! - 1$ prime and whether
infinitely many $n$ have $n!! + 1$ prime, are introduced here as its variants.

*References:*
- [Wolfram MathWorld, Double Factorial Prime](https://mathworld.wolfram.com/DoubleFactorialPrime.html)
- [OEIS A007749](https://oeis.org/A007749)
- [OEIS A080778](https://oeis.org/A080778)
- [OEIS A117141](https://oeis.org/A117141)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer (2004), Problem A2 (factorial primes).
- C. K. Caldwell and Y. Gallot, *On the primality of $n! \pm 1$ and $2 \times 3 \times 5 \times \dots \times p \pm 1$*,
  Math. Comp. **71** (2002), 441–448.
-/

@[expose] public section

namespace DoubleFactorialPrime

open scoped Nat

/--
A *double factorial prime* is a prime number of the form $n!! - 1$ or $n!! + 1$ for some
natural number $n$.
-/
def IsDoubleFactorialPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, n‼ = p + 1 ∨ p = n‼ + 1

/--
**Double factorial prime problem.** Are there infinitely many double factorial primes?
-/
@[category research open, question, AMS 11]
theorem infinite_doubleFactorial_primes :
    {p : ℕ | IsDoubleFactorialPrime p}.Infinite := by
  sorry

/--
Variant asking about the minus sign only: are there infinitely many $n$ such that $n!! - 1$ is
prime? (OEIS A007749 lists these $n$.) This sign-specific question is posed in this file.
-/
@[category research open, question, AMS 11]
theorem infinite_doubleFactorial_primes.minus_one :
    {n : ℕ | Nat.Prime (n‼ - 1)}.Infinite := by
  sorry

/--
Variant asking about the plus sign only: are there infinitely many $n$ such that $n!! + 1$ is
prime? (OEIS A080778 lists these $n$.) This sign-specific question is posed in this file.
-/
@[category research open, question, AMS 11]
theorem infinite_doubleFactorial_primes.plus_one :
    {n : ℕ | Nat.Prime (n‼ + 1)}.Infinite := by
  sorry

/- ### Small double factorial primes and non-examples -/

/-- $2 = 3!! - 1 = 0!! + 1 = 1!! + 1$ is a double factorial prime. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_two : IsDoubleFactorialPrime 2 :=
  ⟨by norm_num, 3, Or.inl rfl⟩

/-- $3 = 2!! + 1$ is a double factorial prime. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_three : IsDoubleFactorialPrime 3 :=
  ⟨by norm_num, 2, Or.inr rfl⟩

/-- $7 = 4!! - 1$ is a double factorial prime. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_seven : IsDoubleFactorialPrime 7 :=
  ⟨by norm_num, 4, Or.inl rfl⟩

/-- $47 = 6!! - 1$ is a double factorial prime. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_47 : IsDoubleFactorialPrime 47 :=
  ⟨by norm_num, 6, Or.inl rfl⟩

/-- $383 = 8!! - 1$ is a double factorial prime. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_383 : IsDoubleFactorialPrime 383 :=
  ⟨by norm_num, 8, Or.inl rfl⟩

/-- $1$ is not a double factorial prime since $1$ is not prime. -/
@[category test, AMS 11]
theorem not_isDoubleFactorialPrime_one : ¬ IsDoubleFactorialPrime 1 :=
  fun h => Nat.not_prime_one h.1

end DoubleFactorialPrime
