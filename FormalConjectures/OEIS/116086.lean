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
# Perfect powers followed by a prime-free gap

This sequence lists the perfect powers $n$ such that there is no prime between $n$ and the next
larger perfect power. A perfect power is a number $x^a$ with $x > 1$ and $a > 1$. The known
terms are $8, 25, 32, 121, 2187, 3125, 32761, 79507, 97336, 503284356$.

*References:*
- [A116086](https://oeis.org/A116086)
- [PlanetMath, *Redmond-Sun conjecture*](https://planetmath.org/redmondsunconjecture)
-/

@[expose] public section

namespace OeisA116086

/-- $n$ is a perfect power, and no number strictly between $n$ and the next larger perfect power
$m$ is prime. -/
def A (n : ℕ) : Prop :=
  n.IsPerfectPower ∧
    ∃ m, m.IsPerfectPower ∧ n < m ∧ ∀ k ∈ Set.Ioo n m, ¬ k.IsPerfectPower ∧ ¬ k.Prime

/-- Base and exponent of a perfect power are bounded by the number itself, so being a perfect
power is a bounded search. -/
@[category API, AMS 11]
theorem isPerfectPower_iff_exists_lt (n : ℕ) :
    n.IsPerfectPower ↔ ∃ k < n + 1, ∃ m < n + 1, 1 < k ∧ 1 < m ∧ k ^ m = n := by
  constructor
  · rintro ⟨k, m, hk, hm, rfl⟩
    refine ⟨k, Nat.lt_succ_of_le (Nat.le_self_pow (by omega) k), m, ?_, hk, hm, rfl⟩
    exact Nat.lt_succ_of_le ((Nat.lt_two_pow_self).le.trans (Nat.pow_le_pow_left hk m))
  · rintro ⟨k, -, m, -, hk, hm, h⟩
    exact ⟨k, m, hk, hm, h⟩

@[category test, AMS 11]
theorem a_8 : A 8 := by
  refine ⟨⟨2, 3, by norm_num, by norm_num, by norm_num⟩, 9,
    ⟨3, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num, fun k hk => ?_⟩
  simp only [Set.mem_Ioo] at hk
  omega

@[category test, AMS 11]
theorem a_25 : A 25 := by
  refine ⟨⟨5, 2, by norm_num, by norm_num, by norm_num⟩, 27,
    ⟨3, 3, by norm_num, by norm_num, by norm_num⟩, by norm_num, fun k hk => ?_⟩
  simp only [Set.mem_Ioo] at hk
  obtain rfl : k = 26 := by omega
  exact ⟨by rw [isPerfectPower_iff_exists_lt]; decide +kernel, by norm_num⟩

@[category test, AMS 11]
theorem a_32 : A 32 := by
  refine ⟨⟨2, 5, by norm_num, by norm_num, by norm_num⟩, 36,
    ⟨6, 2, by norm_num, by norm_num, by norm_num⟩, by norm_num, fun k hk => ?_⟩
  simp only [Set.mem_Ioo] at hk
  obtain ⟨h1, h2⟩ := hk
  interval_cases k <;> exact ⟨by rw [isPerfectPower_iff_exists_lt]; decide +kernel, by norm_num⟩

/-- The prime $5$ lies between $4$ and the next perfect power $8$. -/
@[category test, AMS 11]
theorem not_a_4 : ¬ A 4 := by
  rintro ⟨-, m, hm, h4m, h⟩
  by_cases h5 : m ≤ 5
  · obtain rfl : m = 5 := by omega
    revert hm
    rw [isPerfectPower_iff_exists_lt]
    decide
  · exact (h 5 ⟨by norm_num, by omega⟩).2 (by norm_num)

/--
"There is a conjecture that this sequence is finite." — [A116086](https://oeis.org/A116086)
-/
@[category research open, AMS 11]
theorem conjecture_finite : {n | A n}.Finite := by
  sorry

/-- The ten pairs $(x^a, y^b)$ of perfect powers with no prime between them in the
Redmond-Sun conjecture. -/
def exceptions : Finset (ℕ × ℕ) :=
  {(2 ^ 3, 3 ^ 2), (5 ^ 2, 3 ^ 3), (2 ^ 5, 6 ^ 2), (11 ^ 2, 5 ^ 3), (3 ^ 7, 13 ^ 3),
    (5 ^ 5, 56 ^ 2), (181 ^ 2, 2 ^ 15), (43 ^ 3, 282 ^ 2), (46 ^ 3, 312 ^ 2),
    (22434 ^ 2, 55 ^ 5)}

/--
"Conjecture. (Stephen Redmond & Zhi-Wei Sun) Given positive integers $x$ and $y$, and exponents
$a$ and $b$ (with all these numbers being greater than $1$), if $x^a \neq y^b$, then between
$x^a$ and $y^b$ there are always primes, with only the following ten exceptions: [...]"
— [PlanetMath](https://planetmath.org/redmondsunconjecture)

We order the two perfect powers as $m < n$. The exceptions are listed in `exceptions`.
-/
@[category research open, AMS 11]
theorem redmond_sun (m n : ℕ) (hm : m.IsPerfectPower) (hn : n.IsPerfectPower) (hmn : m < n)
    (hex : (m, n) ∉ exceptions) : ∃ p, p.Prime ∧ m < p ∧ p < n := by
  sorry

end OeisA116086
