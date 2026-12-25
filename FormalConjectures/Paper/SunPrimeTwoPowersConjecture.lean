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
# Sun's $p + 2^a + 2^b$ conjecture

Every odd integer $n > 3$ can be expressed as
$n = p + 2^a + 2^b$ for some prime number $p$ and non-negative integers $a, b \ge 0$.

*References:*
- Zhi-Wei Sun, *On sums of prime powers and powers of 2*, Journal of Number Theory,
  Vol. 133, No. 9, 2013, pp. 2911–2920.
  https://doi.org/10.1016/j.jnt.2013.02.010
-/

@[expose] public section

namespace SunPrimeTwoPowersConjecture

/-- The odd integer `5` is `3 + 2^0 + 2^0`. -/
@[category test, AMS 11]
theorem five_eq_prime_add_two_powers :
    ∃ p a b : ℕ, Nat.Prime p ∧ 5 = p + 2 ^ a + 2 ^ b := by
  refine ⟨3, 0, 0, ?_, ?_⟩
  · norm_num
  · norm_num

/-- The odd integer `7` is `5 + 2^0 + 2^0`. -/
@[category test, AMS 11]
theorem seven_eq_prime_add_two_powers :
    ∃ p a b : ℕ, Nat.Prime p ∧ 7 = p + 2 ^ a + 2 ^ b := by
  refine ⟨5, 0, 0, ?_, ?_⟩
  · norm_num
  · norm_num

/-- The odd integer `11` is `7 + 2^1 + 2^1`. -/
@[category test, AMS 11]
theorem eleven_eq_prime_add_two_powers :
    ∃ p a b : ℕ, Nat.Prime p ∧ 11 = p + 2 ^ a + 2 ^ b := by
  refine ⟨7, 1, 1, ?_, ?_⟩
  · norm_num
  · norm_num

/--
Sun's conjecture: every odd integer $n > 3$ can be expressed as
$n = p + 2^a + 2^b$ for some prime $p$ and non-negative integers $a, b$.
-/
@[category research open, AMS 11]
theorem sun_prime_two_powers_conjecture :
    ∀ n : ℕ, Odd n → 3 < n → ∃ p a b : ℕ, Nat.Prime p ∧ n = p + 2 ^ a + 2 ^ b := by
  sorry

end SunPrimeTwoPowersConjecture
