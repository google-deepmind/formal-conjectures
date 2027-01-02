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
# OEIS A071984

Is there an $n \geq 3$ and a circular arrangement of $1, \dots, n$ such that the sum of any two
adjacent terms is a cube?

*References:*
- [OEIS A071984](https://oeis.org/A071984)
-/

@[expose] public section

namespace OeisA071984

/-- An arrangement of $1, \dots, n$ in a circle in which any two adjacent terms sum to a cube. -/
def IsCubicLoop (n : ℕ) (a : ℕ → ℕ) : Prop :=
  Set.BijOn a (Set.Iio n) (Set.Icc 1 n) ∧
    ∀ i < n, ∃ c : ℕ, a i + a ((i + 1) % n) = c ^ 3

/-- Does a cubic loop exist for some $n \geq 3$? -/
@[category research open, question, AMS 5 11]
theorem exists_cubic_loop : ∃ n : ℕ, 3 ≤ n ∧ ∃ a : ℕ → ℕ, IsCubicLoop n a := by
  sorry

/-- The sum of $3$ and $5$ is a cube. -/
@[category test, AMS 5]
theorem three_add_five_cube : ∃ c : ℕ, 3 + 5 = c ^ 3 := ⟨2, rfl⟩

end OeisA071984
