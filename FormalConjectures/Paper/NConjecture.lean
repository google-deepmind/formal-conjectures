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
# The $n$-conjecture of Browkin and Brzeziński

The $n$-conjecture generalises the $abc$ conjecture (the case $n = 3$) to sums of $n$ terms.
It is the hypothesis of the MathOverflow question
[mathoverflow/190954](https://mathoverflow.net/questions/190954), asked by user
[*joro*](https://mathoverflow.net/users/12481/joro), which derives from it degree bounds for
varieties given by polynomials with few monomials.

Singleton subsums are proper subsums, so the hypothesis that no proper subsum vanishes forces
all $a_i$ to be nonzero.

*Reference:* [BB94] J. Browkin, J. Brzeziński,
[*Some remarks on the abc-conjecture*](https://doi.org/10.2307/2153551),
Math. Comp. 62 (1994), 931-939.
-/

@[expose] public section

namespace NConjecture

/-- The radical of a natural number: the product of its distinct prime factors. -/
def rad (m : ℕ) : ℕ := ∏ p ∈ m.primeFactors, p

@[category test, AMS 11]
theorem rad_twelve : rad 12 = 6 := by
  rw [rad, show (12 : ℕ) = 2 ^ 2 * 3 by rfl, Nat.primeFactors_mul (by norm_num) (by norm_num),
    Nat.primeFactors_pow _ (by norm_num), Nat.Prime.primeFactors (by norm_num),
    Nat.Prime.primeFactors (by norm_num)]
  rfl

@[category test, AMS 11]
theorem rad_one : rad 1 = 1 := by simp [rad]

/--
**The $n$-conjecture.** For every $n \ge 3$ and every $\varepsilon > 0$ there is a constant $C$
such that for all integers $a_1, \dots, a_n$ with $a_1 + \dots + a_n = 0$,
$\gcd(a_1, \dots, a_n) = 1$ and no vanishing proper nonempty subsum,
$$\max_i |a_i| \le C \cdot \operatorname{rad}(a_1 \cdots a_n)^{2n - 5 + \varepsilon}.$$
-/
@[category research open, AMS 11]
theorem n_conjecture :
    ∀ n : ℕ, 3 ≤ n → ∀ ε : ℝ, 0 < ε → ∃ C : ℝ, ∀ a : Fin n → ℤ,
      ∑ i, a i = 0 →
      Finset.univ.gcd a = 1 →
      (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ → ∑ i ∈ S, a i ≠ 0) →
      ∀ i, (|a i| : ℝ) ≤ C * (rad (∏ j, a j).natAbs : ℝ) ^ ((2 * (n : ℝ) - 5) + ε) := by
  sorry

end NConjecture
