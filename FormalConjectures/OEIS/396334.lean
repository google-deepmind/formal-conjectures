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
# OEIS A396334

A396334 lists the nonnegative integers that are palindromes in both binary and balanced ternary.
It is unknown whether this sequence is finite.

*References:*
- [OEIS A396334](https://oeis.org/A396334)
-/

@[expose] public section

namespace OeisA396334

/-- One step of balanced ternary conversion: the least significant digit and the remaining value. -/
def btStep (n : ℕ) : ℤ × ℕ :=
  if n % 3 = 0 then (0, n / 3) else if n % 3 = 1 then (1, n / 3) else (-1, (n + 1) / 3)

/-- Auxiliary balanced ternary digits, least significant first, with fuel. -/
def btAux : ℕ → ℕ → List ℤ
  | 0, _ => []
  | fuel + 1, n => if n = 0 then [] else (btStep n).1 :: btAux fuel (btStep n).2

/-- Balanced ternary representation of $n$ using digits $\{-1, 0, 1\}$, least significant digit first. -/
def balancedTernary (n : ℕ) : List ℤ := if n = 0 then [0] else btAux n n

/-- A number is in A396334 if its binary representation and balanced ternary representation are palindromes. -/
def isA396334 (n : ℕ) : Prop :=
  let bin := Nat.digits 2 n
  let ter := balancedTernary n
  bin.Palindrome ∧ ter.Palindrome

/-- It is conjectured that the set of numbers which are palindromes in both binary and balanced ternary is finite. -/
@[category research open, AMS 11]
theorem conjecture_finite_a396334 : Set.Finite {n : ℕ | isA396334 n} := by
  sorry

/-- Test that 73 is in the sequence. -/
@[category test, AMS 11]
theorem test_73 : isA396334 73 := by
  -- 73 = 64 + 8 + 1, so binary 1001001. Correct.
  unfold isA396334
  refine ⟨?_, ?_⟩ <;> decide +kernel

/-- Test that 2 is not in the sequence. -/
@[category test, AMS 11]
theorem test_2 : ¬isA396334 2 := by
  unfold isA396334
  decide +kernel

end OeisA396334
