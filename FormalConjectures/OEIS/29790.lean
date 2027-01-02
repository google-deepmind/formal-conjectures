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
# Numbers whose decimal digits are absent from their square and cube

The sequence lists the positive integers $k$ such that none of the decimal digits of $k$ appear
in $k^2$ or in $k^3$.

*References:*
- [A029790](https://oeis.org/A029790)
-/

@[expose] public section

namespace OeisA29790

/-- A positive integer $k$ such that none of the decimal digits of $k$ appear in $k^2$ or in $k^3$. -/
def A (k : ℕ) : Prop :=
  0 < k ∧ ∀ d ∈ Nat.digits 10 k, d ∉ Nat.digits 10 (k ^ 2) ∧ d ∉ Nat.digits 10 (k ^ 3)

@[category test, AMS 11]
theorem a_2 : A 2 := by
  unfold A
  decide

@[category test, AMS 11]
theorem a_3 : A 3 := by
  unfold A
  decide

@[category test, AMS 11]
theorem a_7 : A 7 := by
  unfold A
  decide

@[category test, AMS 11]
theorem a_8 : A 8 := by
  unfold A
  decide

@[category test, AMS 11]
theorem a_22 : A 22 := by
  unfold A
  decide

@[category test, AMS 11]
theorem not_a_0 : ¬ A 0 := by
  unfold A
  decide

@[category test, AMS 11]
theorem not_a_4 : ¬ A 4 := by
  unfold A
  decide

/--
There are fewer than $28$ positive integers $k$ such that none of the decimal digits of $k$
appear in $k^2$ or in $k^3$.

"I strongly conjecture that a(28) does not exist.
If a(28) exists, then a(28) > 10^20."
- Manfred Scheucher, [A029790](https://oeis.org/A029790), Jul 23 2015
-/
@[category research open, AMS 11]
theorem fewer_than_28_digit_avoiding :
    ∃ (s : Finset ℕ), (∀ k, k ∈ s ↔ A k) ∧ s.card < 28 := by
  sorry

end OeisA29790
