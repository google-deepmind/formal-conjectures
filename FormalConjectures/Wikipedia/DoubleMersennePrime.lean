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
# Double Mersenne primes

A **double Mersenne number** is a number of the form $M_{M_p} = 2^{2^p - 1} - 1$ where $p$ is
prime, i.e. a Mersenne number whose exponent is itself a Mersenne number. It is prime only if
$M_p$ is prime. The double Mersenne numbers for $p = 2, 3, 5, 7$ are prime:
$M_3 = 7$, $M_7 = 127$, $M_{31} = 2147483647$ and $M_{127}$. Explicit factors are known
showing that $M_{M_p}$ is composite for $p = 11, 13, 17, 19, 23, 29, 31$, and it is believed that
there are no other double Mersenne primes (I. J. Good, 1955).

*References:*
- [Wikipedia, Double Mersenne number](https://en.wikipedia.org/wiki/Double_Mersenne_number)
- [OEIS A077586](https://oeis.org/A077586)
- I. J. Good, *Conjectures concerning the Mersenne numbers*, Math. Comp. **9** (1955), 120–121.
- C. Caldwell, *Mersenne primes: history, theorems and lists*, The Prime Pages.
-/

@[expose] public section

namespace DoubleMersennePrime

set_option maxRecDepth 100000

/-- The *double Mersenne number* $M_{M_p} = 2^{2^p - 1} - 1$. -/
def doubleMersenne (p : ℕ) : ℕ := mersenne (mersenne p)

/--
**Double Mersenne prime conjecture** (Good, 1955). Are $p = 2, 3, 5, 7$ the only primes $p$ for
which the double Mersenne number $2^{2^p - 1} - 1$ is prime?
-/
@[category research open, question, AMS 11]
theorem doubleMersenne_prime_iff :
    ∀ p : ℕ, p.Prime → (doubleMersenne p).Prime → p = 2 ∨ p = 3 ∨ p = 5 ∨ p = 7 := by
  sorry

/--
A double Mersenne number $M_{M_p}$ can be prime only if $M_p$ itself is prime, since a Mersenne
number with composite exponent is composite.
-/
@[category test, AMS 11]
theorem prime_mersenne_of_prime_doubleMersenne {p : ℕ}
    (h : (doubleMersenne p).Prime) : (mersenne p).Prime :=
  Nat.Prime.of_mersenne h

/-- $M_{M_2} = 7$ is prime. -/
@[category test, AMS 11]
theorem prime_doubleMersenne_two : (doubleMersenne 2).Prime := by
  decide +kernel

/-- $M_{M_3} = 127$ is prime. -/
@[category test, AMS 11]
theorem prime_doubleMersenne_three : (doubleMersenne 3).Prime := by
  decide +kernel

/-- $M_{M_5} = 2147483647$ is prime. -/
@[category test, AMS 11]
theorem prime_doubleMersenne_five : (doubleMersenne 5).Prime := by
  have h : doubleMersenne 5 = 2147483647 := by decide +kernel
  rw [h]
  norm_num

/-- $M_{M_{11}} = 2^{2047} - 1$ is composite: it is divisible by $47$. -/
@[category test, AMS 11]
theorem not_prime_doubleMersenne_eleven : ¬ (doubleMersenne 11).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 47) (by decide +kernel) (by decide +kernel) (by decide +kernel)

/-- $M_{M_{13}} = 2^{8191} - 1$ is composite: it is divisible by $338193759479$. -/
@[category test, AMS 11]
theorem not_prime_doubleMersenne_thirteen : ¬ (doubleMersenne 13).Prime :=
  Nat.not_prime_of_dvd_of_lt (m := 338193759479) (by decide +kernel) (by decide +kernel)
    (by decide +kernel)

end DoubleMersennePrime
