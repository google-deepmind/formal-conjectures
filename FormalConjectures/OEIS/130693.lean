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
# OEIS A130693

Powers of 2 whose digits in base 10 are all powers of 2 (i.e., from the set {1, 2, 4, 8}).
The sequence currently consists of 2^0=1, 2^1=2, 2^2=4, 2^3=8, and 2^7=128. It is conjectured that
these are the only such powers of 2.

*References:*
- [OEIS A130693](https://oeis.org/A130693)
-/

@[expose] public section

namespace OeisA130693

/-- A power of 2 whose digits are all powers of 2 (1, 2, 4, or 8). -/
def is_power_of_two_with_digits_powers_of_two (k : ℕ) : Prop :=
  ∀ d ∈ Nat.digits 10 (2 ^ k), d = 1 ∨ d = 2 ∨ d = 4 ∨ d = 8

/-- It is conjectured that the only powers of 2 whose digits are {1, 2, 4, 8} are 2^0, 2^1,
2^2, 2^3, and 2^7. -/
@[category research open, AMS 11]
theorem powers_of_two_with_digits_powers_of_two :
    ∀ k : ℕ, is_power_of_two_with_digits_powers_of_two k →
      2 ^ k = 1 ∨ 2 ^ k = 2 ∨ 2 ^ k = 4 ∨ 2 ^ k = 8 ∨ 2 ^ k = 128 := by
  sorry

end OeisA130693
