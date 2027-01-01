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
# Leyland primes

A *Leyland number* is a number of the form $x^y + y^x$ where $x$ and $y$ are integers greater
than $1$. A *Leyland prime* is a Leyland number that is prime. The first Leyland primes are
$$3^2 + 2^3 = 17, \qquad 9^2 + 2^9 = 593, \qquad 15^2 + 2^{15} = 32993, \qquad
21^2 + 2^{21} = 2097593.$$
If $x^y + y^x$ is an odd prime, then $x$ and $y$ are coprime and of opposite parity.

As for many other families of primes defined by exponential expressions, it is not known whether
there are infinitely many Leyland primes.

*References:*
- [Wikipedia, Leyland number: Leyland primes](https://en.wikipedia.org/wiki/Leyland_number#Leyland_primes)
- [OEIS A094133](https://oeis.org/A094133)
- [MathWorld, Leyland Prime](https://mathworld.wolfram.com/LeylandPrime.html)
-/

@[expose] public section

namespace LeylandPrime

/--
A *Leyland number* is a number of the form $x^y + y^x$ with integers $x, y > 1$.
-/
def IsLeylandNumber (n : ℕ) : Prop :=
  ∃ x y : ℕ, 1 < x ∧ 1 < y ∧ n = x ^ y + y ^ x

/-- A *Leyland prime* is a Leyland number that is prime. -/
def IsLeylandPrime (n : ℕ) : Prop :=
  n.Prime ∧ IsLeylandNumber n

/--
**Leyland prime question.** Are there infinitely many Leyland primes, i.e. primes of the form
$x^y + y^x$ with integers $x, y > 1$?
-/
@[category research open, question, AMS 11]
theorem infinite_leyland_primes : {n : ℕ | IsLeylandPrime n}.Infinite := by
  sorry

/-- $17 = 3^2 + 2^3$ is a Leyland prime. -/
@[category test, AMS 11]
theorem isLeylandPrime_seventeen : IsLeylandPrime 17 :=
  ⟨by norm_num, 3, 2, by norm_num, by norm_num, by norm_num⟩

/-- $593 = 9^2 + 2^9$ is a Leyland prime. -/
@[category test, AMS 11]
theorem isLeylandPrime_593 : IsLeylandPrime 593 :=
  ⟨by norm_num, 9, 2, by norm_num, by norm_num, by norm_num⟩

/-- $8 = 2^2 + 2^2$ is a Leyland number, but not a Leyland prime. -/
@[category test, AMS 11]
theorem isLeylandNumber_eight_and_not_prime : IsLeylandNumber 8 ∧ ¬ IsLeylandPrime 8 :=
  ⟨⟨2, 2, by norm_num, by norm_num, by norm_num⟩, fun h => by
    have := h.1; norm_num at this⟩

/-- $3$ is not a Leyland number: for $x, y > 1$ we have $x^y + y^x \ge 2^2 + 2^2 = 8$. -/
@[category test, AMS 11]
theorem not_isLeylandNumber_three : ¬ IsLeylandNumber 3 := by
  rintro ⟨x, y, hx, hy, h⟩
  have h1 : 2 ^ 2 ≤ x ^ y :=
    (Nat.pow_le_pow_left hx 2).trans (Nat.pow_le_pow_right (by omega) hy)
  have h2 : 2 ^ 2 ≤ y ^ x :=
    (Nat.pow_le_pow_left hy 2).trans (Nat.pow_le_pow_right (by omega) hx)
  omega

end LeylandPrime
