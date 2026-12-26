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
public import FormalConjectures.Wikipedia.CongruentNumber

/-!
# Mathoverflow 519913

A Pythagorean area is the area of a right triangle with positive integer sides.
A congruent number is the area of a right triangle with rational sides.
The conjecture states that every Pythagorean area $N\notin\{6,24,96\}$ is a sum of two
congruent primes.

*References:*
- [mathoverflow/519913](https://mathoverflow.net/questions/519913), asked by user
  [*DURGA SHANKAR AAKODIA*](https://mathoverflow.net/users/583400/durga-shankar-aakodia).
-/

@[expose] public section

namespace Mathoverflow519913

/-- The natural number $N$ is the area of a right triangle with positive integer sides. -/
def IsPythagoreanArea (N : ℕ) : Prop :=
  ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ a ^ 2 + b ^ 2 = c ^ 2 ∧ 2 * N = a * b

/-- Every Pythagorean area other than $6$, $24$, and $96$ is the sum of two congruent primes. -/
@[category research open, AMS 11]
theorem mathoverflow_519913 (N : ℕ) (hN : IsPythagoreanArea N)
    (h6 : N ≠ 6) (h24 : N ≠ 24) (h96 : N ≠ 96) :
    ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ CongruentNumber.congruentNumber p ∧
      CongruentNumber.congruentNumber q ∧ N = p + q := by
  sorry

/-- The $5$-$12$-$13$ triangle has area $30$, and $30=7+23$ with $7$ a congruent prime. -/
@[category test, AMS 11]
theorem mathoverflow_519913.test_thirty :
    IsPythagoreanArea 30 ∧ Nat.Prime 7 ∧ Nat.Prime 23 ∧
      CongruentNumber.congruentNumber 7 ∧ 30 = 7 + 23 := by
  exact ⟨⟨5, 12, 13, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩,
    by norm_num, by norm_num, CongruentNumber.congruentNumber_7, by norm_num⟩

end Mathoverflow519913
