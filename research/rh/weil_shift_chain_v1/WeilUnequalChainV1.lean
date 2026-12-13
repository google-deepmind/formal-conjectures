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

import WeilDyadicPrimeV1

/-! Two unequal steps with a common energy budget. If u > L and
v > L+u/2, every u-edge has one outer and one inner endpoint,
and v-edges only use outer endpoints. -/
open Set MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace AEGIS.WeilShiftChainV1
open WeilWidthArchCorrelationV25 WeilLogCoordinateIsometryV21
open WeilWindowExhaustionV1 WeilDisjointEnergyV2
set_option maxHeartbeats 1200000

private theorem cut (x : ℝ) {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun t => if t < x then f t else g t) :=
  Integrable.piecewise (s := Iio x) measurableSet_Iio hf.integrableOn hg.integrableOn


private theorem edge (x y : ℝ) :
    (128/100) * (y*x) ≤ (37/100)*x^2 + (111/100)*y^2 := by
  nlinarith only [sq_nonneg (37*x - 64*y), sq_nonneg y]

theorem unequal (g : WeilCompactSmoothGV1) {L u v : ℝ} (hw : LogWindowContainsV1 g L)
    (hu : L < u) (hv : L + u/2 < v) (hp : 0 < u) :
    128/100 * ‖logCorrelationV25 g u‖ + 148/100 * ‖logCorrelationV25 g v‖ ≤
      111/100 * energy g.1 := by
  let h (t : ℝ) := ‖logLift g.1 t‖
  let E (t : ℝ) := h t ^ 2
  let P (t : ℝ) := if t < -u/2 then 37/100 * E t else if t < 0 then 111/100 * E t else 0
  let R (t : ℝ) := if t < 0 then 0 else if t < u/2 then 111/100 * E t else 37/100 * E t
  let W (t : ℝ) := if t < -u/2 then 74/100 * E t else 0
  let Z (t : ℝ) := if t < u/2 then 0 else 74/100 * E t
  let f (r t : ℝ) := logLift g.1 (t+r) * conj (logLift g.1 t)
  have hE : Integrable E := logLift_sq_integrable_v25 g
  have h0 : Integrable (fun _ : ℝ => (0:ℝ)) := integrable_zero _ _ _
  have hP : Integrable P := cut (-u/2) (hE.const_mul _) (cut 0 (hE.const_mul _) h0)
  have hR : Integrable R := cut 0 h0 (cut (u/2) (hE.const_mul _) (hE.const_mul _))
  have hW : Integrable W := cut (-u/2) (hE.const_mul _) h0
  have hZ : Integrable Z := cut (u/2) h0 (hE.const_mul _)
  have hsum (t : ℝ) : P t + R t + (W t + Z t) = 111/100 * E t := by
    unfold P R W Z
    split_ifs <;> first | ring1 | exfalso; linarith
  have short (t : ℝ) : 128/100 * ‖f u t‖ ≤ P t + R (t+u) := by
    have hn : 0 ≤ P t + R (t+u) := by unfold P R E; split_ifs <;> positivity
    by_cases hx : logLift g.1 t = 0
    · simpa [f,hx] using hn
    by_cases hy : logLift g.1 (t+u) = 0
    · simpa [f,hy] using hn
    have h1 := (hw (subset_tsupport _ hx)).1
    have h2 := (hw (subset_tsupport _ hy)).2
    rw [show ‖f u t‖ = h (t+u)*h t by simp only [f,h,norm_mul,norm_conj]]
    unfold P R E
    split_ifs <;> first
      | exact edge _ _
      | linarith only [edge (h (t+u)) (h t)]
      | exfalso; linarith
  have long (t : ℝ) : 148/100 * ‖f v t‖ ≤ W t + Z (t+v) := by
    have hn : 0 ≤ W t + Z (t+v) := by unfold W Z E; split_ifs <;> positivity
    by_cases hx : logLift g.1 t = 0
    · simpa [f,hx] using hn
    by_cases hy : logLift g.1 (t+v) = 0
    · simpa [f,hy] using hn
    have h1 := (hw (subset_tsupport _ hx)).1
    have h2 := (hw (subset_tsupport _ hy)).2
    rw [show ‖f v t‖ = h (t+v)*h t by simp only [f,h,norm_mul,norm_conj]]
    unfold W Z E
    rw [if_pos (show t < -u/2 by linarith), if_neg (show ¬ t+v < u/2 by linarith)]
    nlinarith only [sq_nonneg (h t - h (t+v))]
  have hshort := integral_mono ((logCorrelation_integrable_v25 g u).norm.const_mul (128/100))
    (hP.add (hR.comp_add_right u)) short
  have hlong := integral_mono ((logCorrelation_integrable_v25 g v).norm.const_mul (148/100))
    (hW.add (hZ.comp_add_right v)) long
  simp only [Pi.add_apply] at hshort hlong
  rw [integral_const_mul, integral_add hP (hR.comp_add_right u),
    integral_add_right_eq_self R] at hshort
  rw [integral_const_mul, integral_add hW (hZ.comp_add_right v), integral_add_right_eq_self Z] at hlong
  refine (add_le_add ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (f u))
    (by norm_num : (0:ℝ) ≤ 128/100)).trans hshort)
    ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (f v)) (by norm_num : (0:ℝ) ≤ 148/100)).trans hlong)).trans_eq ?_
  rw [← integral_add hP hR, ← integral_add hW hZ]
  have hs1 : Integrable (fun t => P t + R t) := hP.add hR
  have hs2 : Integrable (fun t => W t + Z t) := hW.add hZ
  rw [← integral_add hs1 hs2]
  calc
    _ = ∫ t : ℝ, 111/100 * E t := integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = _ := by rw [integral_const_mul]; exact congrArg (111/100 * ·) (logLift_energy_eq_packet_energy g)

end AEGIS.WeilShiftChainV1
#print axioms AEGIS.WeilShiftChainV1.unequal
