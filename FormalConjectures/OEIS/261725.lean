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
# OEIS A261725

The sequence a(n) is the lexicographically earliest sequence of distinct terms
such that the absolute difference of two successive terms is a power of 10,
and can be computed without carry. Specifically, for any n > 0, the digits of
a(n) and a(n-1) differ in exactly one position, and the transition does not
involve a carry. It is conjectured that this sequence is a permutation of the
nonnegative integers.

*References:*
- [OEIS A261725](https://oeis.org/A261725)
-/

@[expose] public section

namespace OeisA261725

/-- Predicate for two numbers having a difference of 10^e without a carry. -/
def NoCarry (x y : Nat) : Prop :=
  ∃ e : Nat, (y = x + 10 ^ e ∧ (x / 10 ^ e) % 10 ≠ 9) ∨
             (x = y + 10 ^ e ∧ (y / 10 ^ e) % 10 ≠ 9)

/-- Predicate characterizing the sequence a(n) as the greedy choice of unused
natural numbers satisfying the NoCarry condition with the previous term. -/
def IsSeq (a : Nat → Nat) : Prop :=
  ∀ n : Nat, IsLeast {m : Nat | (∀ i, i < n → a i ≠ m) ∧
    (n = 0 ∨ NoCarry (a (n - 1)) m)} (a n)

/-- Conjecture that the greedy sequence a(n) defined by the NoCarry condition
is a bijection from the natural numbers to themselves. -/
@[category research open, AMS 5 11]
theorem conjecture_oeis_a261725_bijective :
    ∀ a : Nat → Nat, IsSeq a → Function.Bijective a := by
  sorry

/-- Test that NoCarry is true for 12 and 22. -/
@[category test, AMS 5 11]
theorem test_nocarry : NoCarry 12 22 := by
  use 1
  left
  constructor
  · norm_num
  · have h : (12 / 10 ^ 1) % 10 = 1 := by norm_num
    rw [h]
    decide

end OeisA261725
