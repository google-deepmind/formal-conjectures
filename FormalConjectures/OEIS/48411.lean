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
# OEIS A48411

A number is in A48411 if it is a square whose consecutive decimal digits
differ by 1. It is conjectured that all such numbers are palindromes.

*References:*
- [OEIS A48411](https://oeis.org/A48411)
-/

@[expose] public section

namespace OeisA48411

/-- Predicate checking if consecutive digits in the decimal representation
differ by 1. -/
def hasConsecutiveDiffOne (n : ℕ) : Prop :=
  let d := Nat.digits 10 n
  ∀ i : ℕ, ∀ h : i + 1 < d.length,
    |(d[i]'(Nat.lt_of_succ_lt h) : ℤ) - (d[i + 1] : ℤ)| = 1

/-- Predicate checking if the number is a decimal palindrome. -/
def isPalindrome (n : ℕ) : Prop :=
  let d := Nat.digits 10 n
  d = d.reverse

/-- All squares whose consecutive digits differ by 1 are palindromes. -/
@[category research open, AMS 11]
theorem all_palindrome :
    ∀ n : ℕ, (∃ m : ℕ, m ^ 2 = n) → hasConsecutiveDiffOne n → isPalindrome n := by
  sorry

end OeisA48411
