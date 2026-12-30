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
# Visibility on the diagonal of the two-dimensional city

*References:*
- [domotorp, MathOverflow 516465](https://mathoverflow.net/questions/516465)
-/

@[expose] public section

namespace Mathoverflow516465

/-- Visible roofs on one axis. Equality in the line-of-sight test is allowed. -/
def visible (f : ℕ → ℕ) (i h : ℕ) : ℕ :=
  ((Finset.range i).filter fun k ↦ ∀ l ∈ Finset.Ioo k i,
    (i - k) * f l ≤ (i - l) * f k + (l - k) * h).card

@[category test, AMS 5]
theorem collinear : visible id 3 3 = 3 := by decide

/-- The least fixed point at a site depends only on sites with smaller
coordinate sum. At the origin both counts vanish. -/
def IsCity (a : ℕ → ℕ → ℕ) : Prop :=
  ∀ i j, IsLeast {h | visible (fun k ↦ a k j) i h + visible (a i) j h = h} (a i j)

/--
Is the main diagonal unbounded? The least fixed point exists because visibility
is nondecreasing in height and bounded by $i+j$. At the first height where
the count is at most the height, the two must be equal.
-/
@[category research open, question, AMS 5]
theorem diagonal_unbounded :
    ∃ a : ℕ → ℕ → ℕ, IsCity a ∧ ∀ M : ℕ, ∃ n, M < a n n := by
  sorry

end Mathoverflow516465
