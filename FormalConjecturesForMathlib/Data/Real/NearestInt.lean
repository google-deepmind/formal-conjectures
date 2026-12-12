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

public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Round

@[expose] public section

/-- The distance from a real number to the nearest integer. -/
noncomputable def distToNearestInt (x : ℝ) : ℝ := |x - round x|

/-- The distance to the nearest integer is nonnegative. -/
@[simp]
theorem distToNearestInt_nonneg (x : ℝ) : 0 ≤ distToNearestInt x := abs_nonneg _

/-- The distance to the nearest integer does not exceed the distance to any integer. -/
theorem distToNearestInt_le (x : ℝ) (z : ℤ) : distToNearestInt x ≤ |x - z| :=
  round_le x z

/-- A lower bound on the distance to the nearest integer bounds every integer distance below. -/
theorem distToNearestInt_ge_iff (x δ : ℝ) :
    δ ≤ distToNearestInt x ↔ ∀ z : ℤ, δ ≤ |x - z| := by
  constructor
  · intro h z
    exact h.trans (distToNearestInt_le x z)
  · intro h
    exact h (round x)

/-- Every real number is within a half of its nearest integer. -/
theorem distToNearestInt_le_half (x : ℝ) : distToNearestInt x ≤ 1 / 2 := by
  unfold distToNearestInt
  refine abs_le.mpr ⟨le_sub_iff_add_le.mpr ?_, sub_le_iff_le_add.mpr ?_⟩
  · simpa [sub_eq_add_neg, add_comm] using (sub_le_iff_le_add.mpr (round_le_add_half x))
  · simpa [add_comm] using (sub_le_iff_le_add.mp (sub_half_lt_round x).le)
