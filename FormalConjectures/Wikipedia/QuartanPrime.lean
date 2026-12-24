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
# Quartan primes

A *quartan prime* is a prime number of the form $x^4 + y^4$ where $x$ and $y$ are positive
integers. The smallest quartan prime is $2 = 1^4 + 1^4$, and the first few odd quartan primes
are $17 = 1^4 + 2^4$, $97 = 2^4 + 3^4$, $257 = 1^4 + 4^4$, $337 = 3^4 + 4^4$,
$641 = 2^4 + 5^4$, $881 = 4^4 + 5^4$. Every odd quartan prime is congruent to $1 \pmod{16}$.

It is a classical open question whether there are infinitely many quartan primes. This would
follow from the Bateman–Horn conjecture (for instance from the case $1 + y^4$), but is not
known unconditionally; by contrast, Friedlander and Iwaniec proved that there are infinitely
many primes of the form $x^2 + y^4$.

*References:*
- [Wikipedia, Quartan prime](https://en.wikipedia.org/wiki/Quartan_prime)
- [OEIS A002645](https://oeis.org/A002645)
- J. Friedlander and H. Iwaniec, *The polynomial $X^2 + Y^4$ captures its primes*,
  Ann. of Math. 148 (1998), 945–1040.
-/

@[expose] public section

namespace QuartanPrime

/--
A *quartan prime* is a prime number of the form $x^4 + y^4$ for positive integers $x$ and $y$.
-/
def IsQuartanPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ p = x ^ 4 + y ^ 4

/--
**Quartan prime question.** Are there infinitely many primes of the form $x^4 + y^4$ with
positive integers $x$ and $y$?
-/
@[category research open, question, AMS 11]
theorem infinite_quartan_primes : {p : ℕ | IsQuartanPrime p}.Infinite := by
  sorry

/-- $2 = 1^4 + 1^4$ is a quartan prime. -/
@[category test, AMS 11]
theorem isQuartanPrime_two : IsQuartanPrime 2 :=
  ⟨by norm_num, 1, 1, by norm_num, by norm_num, by norm_num⟩

/-- $17 = 1^4 + 2^4$ is a quartan prime. -/
@[category test, AMS 11]
theorem isQuartanPrime_seventeen : IsQuartanPrime 17 :=
  ⟨by norm_num, 1, 2, by norm_num, by norm_num, by norm_num⟩

/-- $97 = 2^4 + 3^4$ is a quartan prime. -/
@[category test, AMS 11]
theorem isQuartanPrime_ninety_seven : IsQuartanPrime 97 :=
  ⟨by norm_num, 2, 3, by norm_num, by norm_num, by norm_num⟩

/-- $257 = 1^4 + 4^4$ is a quartan prime. -/
@[category test, AMS 11]
theorem isQuartanPrime_257 : IsQuartanPrime 257 :=
  ⟨by norm_num, 1, 4, by norm_num, by norm_num, by norm_num⟩

/-- $3$ is not a quartan prime: a sum of two positive fourth powers is at least $2$, so $3$
would force both fourth powers to be $1$, but $1 + 1 = 2 \ne 3$. -/
@[category test, AMS 11]
theorem not_isQuartanPrime_three : ¬ IsQuartanPrime 3 := by
  rintro ⟨-, x, y, hx, hy, h⟩
  have hx2 : x ≤ 1 := by
    by_contra h'
    have : 2 ^ 4 ≤ x ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hy2 : y ≤ 1 := by
    by_contra h'
    have : 2 ^ 4 ≤ y ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  interval_cases x; interval_cases y; omega

/-- Every odd quartan prime is congruent to $1 \pmod{16}$. -/
@[category textbook, AMS 11]
theorem IsQuartanPrime.mod_sixteen_eq_one {p : ℕ} (hp : IsQuartanPrime p) (hodd : Odd p) :
    p % 16 = 1 := by
  obtain ⟨-, x, y, -, -, rfl⟩ := hp
  have key : ∀ n : ℕ, n ^ 4 % 16 = 0 ∨ n ^ 4 % 16 = 1 := by
    intro n
    have hn : n % 16 < 16 := Nat.mod_lt _ (by norm_num)
    rw [Nat.pow_mod]
    generalize n % 16 = r at hn ⊢
    interval_cases r <;> decide
  have hx := key x
  have hy := key y
  rw [Nat.odd_iff] at hodd
  omega

end QuartanPrime
