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
# OEIS A051952

Consider the positive integers that are not multiples of $4$, are not of the form $4^a(8b + 7)$,
and are not sums of three positive squares. The known such integers end with $130$.
Is $130$ the largest one?

*References:*
- [OEIS A051952](https://oeis.org/A051952)
-/

@[expose] public section

namespace OeisA051952

/-- Positive integers not divisible by $4$ and not of the form $4^a(8b + 7)$ that are not sums
of three positive squares. -/
def exceptional : Set ℕ :=
  {n | 0 < n ∧ ¬ 4 ∣ n ∧ (¬ ∃ a b : ℕ, n = 4 ^ a * (8 * b + 7)) ∧
    ¬ ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ n = x ^ 2 + y ^ 2 + z ^ 2}

/-- Is $130$ the largest exceptional integer? -/
@[category research open, question, AMS 11]
theorem exceptional_le_130 : ∀ n ∈ exceptional, n ≤ 130 := by
  sorry

/-- The integer $3 = 1^2 + 1^2 + 1^2$ is not exceptional. -/
@[category test, AMS 11]
theorem three_not_exceptional : 3 ∉ exceptional := by
  intro h
  exact h.2.2.2 ⟨1, 1, 1, by decide⟩

end OeisA051952
