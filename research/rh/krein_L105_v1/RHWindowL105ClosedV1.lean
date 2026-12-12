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

import RHKreinClosedV1
import RHWindowL105FinalV1

/-!
# The weighted certificate identity for the closed log window

This uses the coefficients and Mellin normalization of `RHKreinL105BridgeV1`.
The spectral density is divided by the positive moment factor, with the
Fourier variable measured in cycles. No support enlargement is needed.
-/

open MeasureTheory FourierTransform Complex
set_option autoImplicit false
noncomputable section

namespace AEGIS.RHWindowL105ClosedV1
open RHKreinL105BridgeV1 RHKreinHatAtV1 RHKreinL105CheckerV1
open RHKreinZetaBridgeV1 WeilCriticalLineKreinFormV1 RHDyadicDiagonalV13
open WeilWindowExhaustionV1 WeilThreeBlockTranslatedPacketsV22
open WeilAutocorrelationExplicitFormulaV10

theorem fourier_symbol (ξ : ℝ) :
    Fcert (2 * Real.pi * ξ) =
      Wt (2 * Real.pi * ξ) * Scert (2 * Real.pi * ξ) + (∑ i, 𝓕 (Hcol i) ξ).re +
      ∑ l, 2 * (dB l * ((2 * Real.pi * I * ξ) ^ jB l *
        Complex.exp (↑(2 * Real.pi * ξ * (21/20)) * I))).re := by
  have hh := hat_sum_re (2 * Real.pi * ξ)
  rw [two_pi_div] at hh
  have hd := delta_sum_re (2 * Real.pi * ξ)
  have hi : I * ((2 * Real.pi * ξ : ℝ) : ℂ) = 2 * (Real.pi : ℂ) * I * ξ := by
    push_cast
    ring
  rw [hi] at hd
  rw [hh, hd, Scert_eq]
  rfl

/-- The exact zero quadratic as an integral against the certified symbol.
The condition on `2*r` is non-strict. -/
theorem quadratic_eq_integral (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g)
    (r a : ℝ) (hr : 0 ≤ r) (hw : HalfWidthAt g r a) (hle : 2 * r ≤ 21 / 20) :
    (∑' rho : RiemannNontrivialZeroIndexV2,
      WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re =
      (1 / (2 * Real.pi)) * ∫ t : ℝ, Fcert t * (Nr g t / Wt t) := by
  obtain ⟨G, hc, hs, hNr⟩ := Nr_factor g r a hr hw hm
  have hn (ξ : ℝ) : Nr g (2 * Real.pi * ξ) =
      Wt (2 * Real.pi * ξ) * Complex.normSq (𝓕 G ξ) := by rw [hNr, two_pi_div]
  have he (ξ : ℝ) : Wt (2 * Real.pi * ξ) * Scert (2 * Real.pi * ξ) *
      Complex.normSq (𝓕 G ξ) = Scert (2 * Real.pi * ξ) * Nr g (2 * Real.pi * ξ) := by
    rw [hn]; ring
  have hi : Integrable (fun ξ => Wt (2 * Real.pi * ξ) * Scert (2 * Real.pi * ξ) *
      Complex.normSq (𝓕 G ξ)) :=
    ((scertNr_integrable g).comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)).congr
      (Filter.Eventually.of_forall fun ξ => (he ξ).symm)
  have key := RHKreinClosedV1.erase_corrections G hc _ _ hs (21 / 20) (by linarith)
    (fun ξ => Fcert (2 * Real.pi * ξ))
    (fun ξ => Wt (2 * Real.pi * ξ) * Scert (2 * Real.pi * ξ)) Hcol
    (fun i => continuous_const.mul (hatAt_continuous (uAt i)))
    (fun i => (hatAt_integrable (uAt i)).const_mul _)
    (fun i => ((hatAt_fourier_integrable (uAt i)).const_mul ((cAt i : ℝ) : ℂ)).congr
      (Filter.Eventually.of_forall fun ξ => (fourier_const_mul' (hatAt (uAt i)) _ ξ).symm))
    (fun i u hu => by
      unfold Hcol
      rw [hatAt_zero (uAt i) (by unfold uAt; linarith [Nat.cast_nonneg (α := ℝ) i.val]), mul_zero])
    dB jB hi fourier_symbol
  have hp (t : ℝ) : Wt t ≠ 0 := by unfold Wt; positivity
  rw [zero_quadratic_eq_scert g hm r a hw (by linarith [Real.log_three_gt_d9]),
    ← integral_two_pi (fun t => Scert t * Nr g t),
    ← integral_two_pi (fun t => Fcert t * (Nr g t / Wt t))]
  simp_rw [he] at key
  rw [← key]
  congr 1
  funext ξ
  rw [hn, mul_div_cancel_left₀ _ (hp _)]

/-- The full closed log window, with the original finite certificate as input. -/
theorem window_closed : WindowArithmeticNonpositiveV1 (21 / 40) := by
  intro g hm hwindow
  have hw : HalfWidthAt g (21 / 40) 0 := by
    simpa [HalfWidthAt, LogSupportIn, LogWindowContainsV1] using hwindow
  apply (autocorrelation_arithmetic_nonpositive_iff_zero_nonnegative_v10 g hm).mpr
  rw [quadratic_eq_integral g hm _ _ (by norm_num) hw (by norm_num)]
  refine mul_nonneg (by positivity) (integral_nonneg fun t => mul_nonneg ?_ ?_)
  · have ha : 0 ≤ Fcert |t| := by
      rcases le_or_gt |t| 3000 with h | h
      · exact RHKreinL105AllV1.fcert_finite _ (by simp) (by simpa using h)
      · exact RHKreinL105TailV1.tail_nonneg 120 256 3000 RHKreinL105AllV1.tail_check _
          (by push_cast; exact h.le)
    rcases le_total 0 t with ht | ht
    · rwa [abs_of_nonneg ht] at ha
    · rwa [abs_of_nonpos ht, RHKreinL105TailV1.Fcert_even] at ha
  · exact div_nonneg (Nr_nonneg g t) (by unfold Wt; positivity)

/-- All smaller windows inherit the arithmetic sign. -/
theorem window_le {L : ℝ} (h : L ≤ 21 / 40) : WindowArithmeticNonpositiveV1 L :=
  windowArithmeticNonpositive_mono_v1 h window_closed

/-- Apply the connected criterion to the strictly larger windows only. -/
theorem rh_of_strict_windows
    (h : ∀ L : ℝ, 21 / 40 < L → WindowArithmeticNonpositiveV1 L) :
    _root_.RiemannHypothesis := by
  apply RHWindowL105FinalV1.rh_of_windows_from_21_40
  intro L hL
  rcases hL.eq_or_lt with hEq | hlt
  · exact window_le hEq.ge
  · exact h L hlt

#print axioms quadratic_eq_integral
#print axioms window_le
#print axioms rh_of_strict_windows
#print axioms window_closed
end AEGIS.RHWindowL105ClosedV1
