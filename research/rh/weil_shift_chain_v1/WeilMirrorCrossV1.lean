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

import WeilThreeBlockCrossPrimeV28
import WeilWindowExhaustionV1
import RestrictedWeilCriterionKernelBridgeV10

/-!
# Reflection cancellation on arbitrary log windows

V28 converts the mixed autocorrelation into a log correlation. The
reflected pair of evaluations cancels for opposite parity at every
positive argument, before summing the von Mangoldt weights.
-/

open MeasureTheory Set Complex
open scoped ComplexConjugate ContDiff
noncomputable section
namespace AEGIS.WeilMirrorCrossV1
open WeilLogCoordinateIsometryV21 WeilThreeBlockCrossPrimeV28
open WeilMixedClosureV2 WeilMixedAlgebraV2

def Sym (g : WeilCompactSmoothGV1) : Prop :=
  ∀ t, logLift g.1 (-t) = logLift g.1 t

def Anti (g : WeilCompactSmoothGV1) : Prop :=
  ∀ t, logLift g.1 (-t) = -logLift g.1 t

variable {a b : WeilCompactSmoothGV1}

theorem cross_odd (ha : Sym a) (hb : Anti b) (u : ℝ) :
    logCrossV28 a b (-u) = -logCrossV28 a b u := by
  unfold logCrossV28
  rw [← integral_neg_eq_self, ← integral_neg]
  apply integral_congr_ae
  filter_upwards [] with v
  rw [← neg_add, ha, hb, map_neg, mul_neg]

theorem cancel (ha : Sym a) (hb : Anti b) {x : ℝ} (hx : 0 < x) :
    mixed a b x + (1 / (x : ℂ)) * mixed a b x⁻¹ = 0 := by
  let u := Real.log x
  have hu : x = Real.exp u := (Real.exp_log hx).symm
  rw [hu]
  have h := cross_odd ha hb u
  rw [logCross_eq_mixed_v28, logCross_eq_mixed_v28, Real.exp_neg, neg_div,
    Real.exp_neg, ofReal_inv] at h
  have hp : (Real.exp (u/2) : ℂ) ≠ 0 := by exact_mod_cast (Real.exp_pos _).ne'
  have hs : (Real.exp u : ℂ) =
      (Real.exp (u/2) : ℂ) * (Real.exp (u/2) : ℂ) := by
    rw [← ofReal_mul, ← Real.exp_add, add_halves]
  rw [show (1 / (Real.exp u : ℂ)) =
      (Real.exp (u/2) : ℂ)⁻¹ * (Real.exp (u/2) : ℂ)⁻¹ by rw [hs, one_div, mul_inv], mul_assoc, h]
  field_simp
  ring

theorem at_one (ha : Sym a) (hb : Anti b) : mixed a b 1 = 0 := by
  have h := cancel ha hb (show (0:ℝ) < 1 by norm_num)
  simp only [ofReal_one, div_one, one_mul, inv_one] at h
  exact (add_self_eq_zero.mp h)

theorem prime_zero (ha : Sym a) (hb : Anti b) (n : ℕ) :
    WeilPrimeTermV1 (mixed a b) n = 0 := by
  have h := cancel ha hb (show (0:ℝ) < ((n+1:ℕ) : ℝ) by positivity)
  rw [ofReal_natCast] at h
  exact mul_eq_zero_of_right _ h

theorem arch_zero (ha : Sym a) (hb : Anti b) {x : ℝ} (hx : 0 < x) :
    WeilArchimedeanIntegrandV1 (mixed a b) x = 0 := by
  rw [WeilArchimedeanIntegrandV1, cancel ha hb hx, at_one ha hb, mul_zero, sub_zero, zero_div]

theorem cross_zero (ha : Sym a) (hb : Anti b) : B a b = 0 := by
  have h : WeilArchimedeanIntegralV1 (mixed a b) = 0 := by
    unfold WeilArchimedeanIntegralV1
    apply setIntegral_eq_zero_of_forall_eq_zero
    intro x hx
    exact arch_zero ha hb (zero_lt_one.trans hx)
  simp only [B, WeilExplicitRightSideV1, WeilPrimeSumV1, h, at_one ha hb,
    prime_zero ha hb, tsum_zero, mul_zero, add_zero]

theorem combo (ha : Sym a) (hb : Anti b) (w : ℂ) :
    B (addPacket a (scalePacket w b)) (addPacket a (scalePacket w b)) =
      B a a + w * conj w * B b b := by
  have h := B_hermitian a b
  rw [cross_zero ha hb, map_zero] at h
  simp only [B_add_left, B_add_right, B_scale_left, B_scale_right, Complex.star_def, h, cross_zero ha hb]
  ring

end AEGIS.WeilMirrorCrossV1
#print axioms AEGIS.WeilMirrorCrossV1.prime_zero
#print axioms AEGIS.WeilMirrorCrossV1.arch_zero
#print axioms AEGIS.WeilMirrorCrossV1.cross_zero
#print axioms AEGIS.WeilMirrorCrossV1.combo
