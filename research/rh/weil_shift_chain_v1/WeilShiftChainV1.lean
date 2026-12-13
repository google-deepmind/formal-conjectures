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

import WeilMirrorWindowV1
import Mathlib.MeasureTheory.Function.Floor

/-!
# Signed log-shift chains in an arbitrary window

An edge t → t+u uses w i units at t and b-w (i+1) at t+u.
The two charges at a site total b. The strict span condition permits
at most N sites on each orbit. No moment or sign assumption is needed.
-/
open Set MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace AEGIS.WeilShiftChainV1
open WeilWidthArchCorrelationV25 WeilLogCoordinateIsometryV21
open WeilWindowExhaustionV1 WeilDisjointEnergyV2
set_option maxHeartbeats 800000

private theorem two (x y a d : ℝ) (ha : 0 ≤ a) (h : 1 ≤ a * d) :
    2 * (y * x) ≤ a * x^2 + d * y^2 := by
  have hp : 0 < a := ha.lt_of_ne fun he => by rw [← he, zero_mul] at h; norm_num at h
  apply le_of_mul_le_mul_left _ hp
  nlinarith only [sq_nonneg (a * x - y), mul_le_mul_of_nonneg_right h (sq_nonneg y)]

theorem chain (g : WeilCompactSmoothGV1) {L u : ℝ} (hw : LogWindowContainsV1 g L)
    (hu : 0 < u) (N : ℕ) (hspan : 2 * L < N * u)
    (b : ℝ) (w : ℕ → ℝ) (hr : ∀ i, 0 ≤ w i ∧ w i ≤ b)
    (he : ∀ i : ℕ, i + 1 < N → 1 ≤ w i * (b - w (i+1))) :
    2 * ‖logCorrelationV25 g u‖ ≤ b * energy g.1 := by
  let I : ℝ → ℕ := fun t => ⌊(t + L) / u⌋₊
  let W : ℝ → ℝ := fun t => w (I t)
  let E : ℝ → ℝ := fun t => ‖logLift g.1 t‖^2
  let P : ℝ → ℝ := fun t => W t * E t
  let R : ℝ → ℝ := fun t => b * E t - P t
  let f : ℝ → ℂ := fun t => logLift g.1 (t+u) * conj (logLift g.1 t)
  have hW : Measurable W := (measurable_of_countable w).comp
    (show Measurable I from (measurable_id.add_const L |>.div_const u).nat_floor)
  have hE : Integrable E := logLift_sq_integrable_v25 g
  have hP : Integrable P := hE.bdd_mul (c := b) hW.aestronglyMeasurable
    (Filter.Eventually.of_forall fun t => by
      simpa only [Real.norm_eq_abs, W, abs_of_nonneg (hr (I t)).1] using (hr (I t)).2)
  have hR : Integrable R := (hE.const_mul b).sub hP
  have h : ∀ t : ℝ, 2 * ‖f t‖ ≤ P t + R (t+u) := by
    intro t
    have hp : 0 ≤ P t := mul_nonneg (hr _).1 (sq_nonneg _)
    have hd : 0 ≤ R (t+u) :=
      sub_nonneg.mpr (mul_le_mul_of_nonneg_right (hr _).2 (sq_nonneg _))
    by_cases hx : logLift g.1 t = 0
    · simpa [f, hx] using add_nonneg hp hd
    by_cases hy : logLift g.1 (t+u) = 0
    · simpa [f, hy] using add_nonneg hp hd
    have h0 : 0 ≤ (t+L)/u := div_nonneg (by linarith [(hw (subset_tsupport _ hx)).1]) hu.le
    have hs : I (t+u) = I t + 1 := by
      unfold I
      rw [show (t+u+L)/u = (t+L)/u + 1 by field_simp; ring, Nat.floor_add_one h0]
    have ht : I t + 1 < N := by
      rw [← hs]
      unfold I
      rw [Nat.floor_lt (div_nonneg (by linarith [(hw (subset_tsupport _ hy)).1]) hu.le),
        div_lt_iff₀ hu]
      linarith [(hw (subset_tsupport _ hy)).2]
    have hw' : 1 ≤ W t * (b - W (t+u)) := by unfold W; rw [hs]; exact he _ ht
    simpa only [f, norm_mul, norm_conj, R, P, E, sub_mul] using
      two ‖logLift g.1 t‖ ‖logLift g.1 (t+u)‖ (W t) (b-W (t+u)) (hr _).1 hw'
  calc
    2 * ‖logCorrelationV25 g u‖ ≤ 2 * ∫ t : ℝ, ‖f t‖ :=
      mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm f) (by norm_num)
    _ = ∫ t : ℝ, 2 * ‖f t‖ := (integral_const_mul _ _).symm
    _ ≤ ∫ t : ℝ, P t + R (t+u) :=
      integral_mono ((logCorrelation_integrable_v25 g u).norm.const_mul 2)
        (hP.add (hR.comp_add_right u)) h
    _ = b * energy g.1 := by
      rw [integral_add hP (hR.comp_add_right u), integral_add_right_eq_self R]
      unfold R
      rw [integral_sub (hE.const_mul b) hP, integral_const_mul, add_sub_cancel]
      exact congrArg (b * ·) (logLift_energy_eq_packet_energy g)

end AEGIS.WeilShiftChainV1
#print axioms AEGIS.WeilShiftChainV1.chain
