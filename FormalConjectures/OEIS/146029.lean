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
# OEIS A146029

A146029 lists the numbers whose representations in every base from $2$ to $17$ use only the
digits $0$ through $8$. It is conjectured that the only such numbers are
$0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18$.

*References:*
- [OEIS A146029](https://oeis.org/A146029)
-/

@[expose] public section

namespace OeisA146029

/-- In every base from $2$ to $17$, all digits of $m$ are at most $8$. -/
def IsSmallDigits (m : ℕ) : Prop :=
  ∀ b : ℕ, 2 ≤ b → b ≤ 17 → ∀ d ∈ Nat.digits b m, d ≤ 8

/-- The known terms are the only numbers with digits at most $8$ in every base from $2$ to $17$. -/
@[category research open, AMS 11]
theorem small_digits_complete :
    {m : ℕ | IsSmallDigits m} = ({0, 1, 2, 3, 4, 5, 6, 7, 8, 17, 18} : Set ℕ) := by
  sorry

/-- Zero has the required digit property. -/
@[category test, AMS 11]
theorem zero_isSmallDigits : IsSmallDigits 0 := by
  intro b _ _ d hd
  simp at hd

end OeisA146029
