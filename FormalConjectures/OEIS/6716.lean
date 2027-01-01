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
# Squares using only the digits $1$, $4$ and $9$

The sequence lists positive squares in which every decimal digit is one of $1$, $4$ or $9$.
A square may use fewer than three distinct digits.

*References:*
- [A006716](https://oeis.org/A006716)
-/

@[expose] public section

namespace OeisA6716

/-- A square with all digits in $\{1,4,9\}$. Positivity excludes the empty digit list at $0$. -/
def A (n : ℕ) : Prop :=
  0 < n ∧ IsSquare n ∧ ∀ d ∈ Nat.digits 10 n, d = 1 ∨ d = 4 ∨ d = 9

instance (n : ℕ) : Decidable (A n) := by
  unfold A
  infer_instance

@[category test, AMS 11]
theorem a_1 : A 1 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : A 4 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : A 9 := by decide +kernel

@[category test, AMS 11]
theorem a_49 : A 49 := by decide +kernel

@[category test, AMS 11]
theorem a_144 : A 144 := by decide +kernel

/-- The square $107^2 = 11449$ uses all three digits. -/
@[category test, AMS 11]
theorem a_11449 : A 11449 := by decide +kernel

@[category test, AMS 11]
theorem a_0 : ¬ A 0 := by decide +kernel

@[category test, AMS 11]
theorem a_14 : ¬ A 14 := by decide +kernel

@[category test, AMS 11]
theorem a_16 : ¬ A 16 := by decide +kernel

@[category test, AMS 11]
theorem a_100 : ¬ A 100 := by decide +kernel

@[category test, AMS 11]
theorem no_zero_digit {n : ℕ} (hn : A n) : 0 ∉ Nat.digits 10 n := by
  intro h
  have hz := hn.2.2 0 h
  norm_num at hz

/--
"This is probably a finite sequence, but that is only a conjecture."
-/
@[category research open, AMS 11]
theorem finite_squares : {n : ℕ | A n}.Finite := by
  sorry

end OeisA6716
