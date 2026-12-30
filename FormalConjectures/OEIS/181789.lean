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
# OEIS A181789

A biperiod square is a square integer whose decimal representation consists of a sequence
of digits repeated twice in order. An equipandigital biperiod square is a biperiod square
in which each of the ten decimal digits occurs the same non-zero number of times. It is
unknown whether any equipandigital biperiod square exists.

*References:*
- [OEIS A181789](https://oeis.org/A181789).
-/

@[expose] public section

namespace OeisA181789

/-- A positive integer `s` is a biperiod square if `s` is a square and there exist `d ≥ 1`
and `m` with UI/decimal digit length `d` such that `s = m * (10 ^ d + 1)`. -/
def IsBiperiodSquare (s : ℕ) : Prop :=
  0 < s ∧ (∃ k : ℕ, s = k ^ 2) ∧
    ∃ d m : ℕ, 1 ≤ d ∧ (Nat.digits 10 m).length = d ∧ s = m * (10 ^ d + 1)

/-- An integer `s` is equipandigital if every decimal digit 0..9 occurs the same non-zero
number of times in its decimal representation. -/
def IsEquipandigital (s : ℕ) : Prop :=
  ∃ k : ℕ, 1 ≤ k ∧ ∀ digit ∈ List.range 10, (Nat.digits 10 s).count digit = k

/-- Ondrejka's Problem 1130(b): Does there exist an equipandigital biperiod square? -/
@[category research open, AMS 11]
theorem exists_equipandigital_biperiod_square :
    ∃ s : ℕ, IsBiperiodSquare s ∧ IsEquipandigital s := by
  sorry

end OeisA181789
