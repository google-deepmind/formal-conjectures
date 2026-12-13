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

import WeilShiftPrimeV1

/-!
# A joint charge for the steps u and 2u

When 2L < 3u there are at most three sites. For the pair of steps,
the end sites each pay α for one short edge and 1/2 for the long edge.
The middle site pays β for each short edge. The equality 4αβ=2
is the square completion for the short edges.
-/
open Set MeasureTheory Complex
open scoped ComplexConjugate
noncomputable section
namespace AEGIS.WeilShiftChainV1
open WeilWidthArchCorrelationV25 WeilLogCoordinateIsometryV21
open WeilWindowExhaustionV1 WeilDisjointEnergyV2
set_option maxHeartbeats 1200000

def rate : ℝ := (1 + Real.sqrt 17) / 4

theorem rate_lt : rate < 3 / 2 := by
  unfold rate
  nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]

private theorem charge (a d x y : ℝ) (ha : 0 < a) (had : 4 * a * d = 2) :
    Real.sqrt 2 * (y*x) ≤ a*x^2 + d*y^2 := by
  apply le_of_mul_le_mul_left _ (show 0 < 4 * a by positivity)
  have h : (Real.sqrt 2 * y)^2 = 4 * a * d * y^2 := by
    rw [mul_pow, Real.sq_sqrt (by norm_num), had]
  linarith only [sq_nonneg (2*a*x - Real.sqrt 2 * y),
    show (Real.sqrt 2)^2 * y^2 = 4 * a * d * y^2 by rw [← mul_pow, h]]

private theorem cut (x : ℝ) {f g : ℝ → ℝ} (hf : Integrable f) (hg : Integrable g) :
    Integrable (fun t => if t < x then f t else g t) :=
  Integrable.piecewise (s := Iio x) measurableSet_Iio hf.integrableOn hg.integrableOn

theorem double (g : WeilCompactSmoothGV1) {L u : ℝ} (hw : LogWindowContainsV1 g L)
    (hu : 0 < u) (hs : 2 * L < 3 * u) :
    Real.sqrt 2 * ‖logCorrelationV25 g u‖ + ‖logCorrelationV25 g (2*u)‖ ≤
      rate * energy g.1 := by
  let a := rate - 1/2
  let d := rate / 2
  have h17 := Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)
  have ha : 0 < a := by unfold a rate; nlinarith [Real.sqrt_nonneg 17]
  have hd : 0 < d := by unfold d rate; positivity
  have had : 4 * a * d = 2 := by unfold a d rate; nlinarith only [h17]
  let v (t : ℝ) := ‖logLift g.1 t‖
  let E (t : ℝ) := v t ^ 2
  let P (t : ℝ) := if t < -L+u then a * E t else if t < -L+2*u then d * E t else 0
  let R (t : ℝ) := if t < -L+u then 0 else if t < -L+2*u then d * E t else a * E t
  let W (t : ℝ) := if t < -L+u then E t / 2 else 0
  let Z (t : ℝ) := if t < -L+2*u then 0 else E t / 2
  let f (r t : ℝ) := logLift g.1 (t+r) * conj (logLift g.1 t)
  have hE : Integrable E := logLift_sq_integrable_v25 g
  have h0 : Integrable (fun _ : ℝ => (0:ℝ)) := integrable_zero _ _ _
  have hP : Integrable P := cut (-L+u) (hE.const_mul a) (cut (-L+2*u) (hE.const_mul d) h0)
  have hR : Integrable R := cut (-L+u) h0 (cut (-L+2*u) (hE.const_mul d) (hE.const_mul a))
  have hW : Integrable W := cut (-L+u) (hE.div_const 2) h0
  have hZ : Integrable Z := cut (-L+2*u) h0 (hE.div_const 2)
  have hsum (t : ℝ) : P t + R t + (W t + Z t) = rate * E t := by
    unfold P R W Z a d
    split_ifs <;> first | ring1 | exfalso; linarith
  have short (t : ℝ) : Real.sqrt 2 * ‖f u t‖ ≤ P t + R (t+u) := by
    have hn : 0 ≤ P t + R (t+u) := by unfold P R E; split_ifs <;> positivity
    by_cases hx : logLift g.1 t = 0
    · simpa [f,hx] using hn
    by_cases hy : logLift g.1 (t+u) = 0
    · simpa [f,hy] using hn
    have h1 := (hw (subset_tsupport _ hx)).1
    have h2 := (hw (subset_tsupport _ hy)).2
    rw [show ‖f u t‖ = v (t+u)*v t by simp only [f, v, norm_mul, norm_conj]]
    unfold P R E
    split_ifs <;> first
      | exact charge a d _ _ ha had
      | exact charge d a _ _ hd (by linarith only [had])
      | exfalso; linarith
  have long (t : ℝ) : ‖f (2*u) t‖ ≤ W t + Z (t+2*u) := by
    have hn : 0 ≤ W t + Z (t+2*u) := by unfold W Z E; split_ifs <;> positivity
    by_cases hx : logLift g.1 t = 0
    · simpa [f,hx] using hn
    by_cases hy : logLift g.1 (t+2*u) = 0
    · simpa [f,hy] using hn
    have h1 := (hw (subset_tsupport _ hx)).1
    have h2 := (hw (subset_tsupport _ hy)).2
    rw [show ‖f (2*u) t‖ = v (t+2*u)*v t by simp only [f,v,norm_mul,norm_conj]]
    unfold W Z E
    rw [if_pos (show t < -L+u by linarith), if_neg (show ¬ t+2*u < -L+2*u by linarith)]
    nlinarith only [sq_nonneg (v t - v (t+2*u))]
  have hshort := integral_mono ((logCorrelation_integrable_v25 g u).norm.const_mul (Real.sqrt 2))
    (hP.add (hR.comp_add_right u)) short
  have hlong := integral_mono (logCorrelation_integrable_v25 g (2*u)).norm
    (hW.add (hZ.comp_add_right (2*u))) long
  simp only [Pi.add_apply] at hshort hlong
  rw [integral_const_mul, integral_add hP (hR.comp_add_right u),
    integral_add_right_eq_self R] at hshort
  rw [integral_add hW (hZ.comp_add_right (2*u)), integral_add_right_eq_self Z] at hlong
  refine (add_le_add ((mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm (f u))
    (Real.sqrt_nonneg 2)).trans hshort)
    ((norm_integral_le_integral_norm (f (2*u))).trans hlong)).trans_eq ?_
  rw [← integral_add hP hR, ← integral_add hW hZ]
  have hs1 : Integrable (fun t => P t + R t) := hP.add hR
  have hs2 : Integrable (fun t => W t + Z t) := hW.add hZ
  rw [← integral_add hs1 hs2]
  calc
    _ = ∫ t : ℝ, rate * E t := integral_congr_ae (Filter.Eventually.of_forall hsum)
    _ = _ := by rw [integral_const_mul]; exact congrArg (rate * ·) (logLift_energy_eq_packet_energy g)

end AEGIS.WeilShiftChainV1
#print axioms AEGIS.WeilShiftChainV1.rate_lt
#print axioms AEGIS.WeilShiftChainV1.double
