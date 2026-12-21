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
import Mathlib

/-! The double-angle comparison was used by Wentao Li in formal-conjectures #9384
and by synsis in #9444. Here we retain the entire difference as an equality. -/

namespace Batch076

noncomputable def flint (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1)^3 * Real.sin (n + 1)^2)
noncomputable def cookson (n : ℕ) : ℝ := 1 / (((n : ℝ) + 1)^3 * Real.cos (n + 1)^2)

theorem no_zero (n : ℕ) : Real.sin (2 * ((n : ℝ) + 1)) ≠ 0 := by
  intro h
  obtain ⟨k, hk⟩ := Real.sin_eq_zero_iff.mp h
  have hn : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
  have hkr : (k : ℝ) ≠ 0 := by
    intro he
    rw [he, zero_mul] at hk
    linarith
  apply irrational_pi
  refine ⟨2 * ((n : ℚ) + 1) / k, ?_⟩
  push_cast
  apply (div_eq_iff hkr).mpr
  linarith

theorem difference (n : ℕ) : cookson n = 32 * flint (2 * n + 1) - flint n := by
  unfold cookson flint
  push_cast
  rw [show (2 : ℝ) * n + 1 + 1 = 2 * (n + 1) by ring]
  have h := no_zero n
  rw [Real.sin_two_mul] at h ⊢
  have hs : Real.sin ((n : ℝ) + 1) ≠ 0 := fun e => h (by rw [e]; ring)
  have hc : Real.cos ((n : ℝ) + 1) ≠ 0 := fun e => h (by rw [e]; ring)
  have hn : (n : ℝ) + 1 ≠ 0 := by positivity
  field_simp
  nlinarith [Real.sin_sq_add_cos_sq ((n : ℝ) + 1)]

theorem transfer
    (h : Summable (fun n : ℕ => 1 / (((n + 1 : ℕ) : ℝ)^3 * Real.sin (n + 1 : ℕ)^2))) :
    Summable (fun n : ℕ => 1 / ((((n + 1) : ℝ)^3) * (Real.cos (n + 1)^2))) := by
  have hf : Summable flint := by
    unfold flint
    simpa only [Nat.cast_add, Nat.cast_one] using h
  have hi : Function.Injective (fun n : ℕ => 2 * n + 1) := by
    intro a b hab
    dsimp at hab
    omega
  change Summable cookson
  exact (((hf.comp_injective hi).mul_left 32).sub hf).congr (fun n => (difference n).symm)

#print axioms no_zero
#print axioms difference
#print axioms transfer
end Batch076
