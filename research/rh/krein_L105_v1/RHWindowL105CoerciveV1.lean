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

import RHWindowL105ClosedV1
import RHKreinL105SignedTailV1
import RHPlancherelPacketV1

/-!
# Coercivity at the closed 21/20 log width

The missing powers of a polynomial give zero Fourier pairings beyond the
difference interval. Three lifts produce 1 - (1 - z)^8. Raising this to power
2200 puts its first frequency at 2200/2048 ≥ 21/20 while keeping its real
part above 1/2 for |t| ≤ 256. The signed tail pays for the rest.

The last two theorems use the actual explicit formula and Plancherel to
bound the arithmetic side in the physical log-profile norm.
-/

open MeasureTheory Complex FourierTransform
open scoped ContDiff
noncomputable section
set_option autoImplicit false

namespace AEGIS.L105Filter
open RHKreinZetaBridgeV1 WeilCriticalLineKreinFormV1 RHDyadicDiagonalV13

def liftPhase (z : ℂ) := z * (2 - z)

/-- Above a cutoff all these moments vanish, with genuine integrability. -/
def Missing (w z : ℝ → ℂ) (N : ℕ) : Prop :=
  ∀ n : ℕ, N ≤ n → Integrable (fun x => w x * z x ^ n) ∧
    (∫ x, w x * z x ^ n) = 0

/-- Doubling the order of contact at 1 preserves the absence of low powers. -/
theorem Missing.lift {w z : ℝ → ℂ} {N : ℕ} (h : Missing w z N) :
    Missing w (fun x => liftPhase (z x)) N := by
  have aux (j k : ℕ) (hk : N ≤ k) :
      Integrable (fun x => w x * z x ^ k * (2 - z x) ^ j) ∧
      (∫ x, w x * z x ^ k * (2 - z x) ^ j) = 0 := by
    induction j generalizing k with
    | zero => simpa using h k hk
    | succ j ih =>
      obtain ⟨hi, hz⟩ := ih k hk
      obtain ⟨hi', hz'⟩ := ih (k+1) (by omega)
      have he : (fun x => w x * z x ^ k * (2 - z x) ^ (j+1)) =
          fun x => 2 * (w x * z x ^ k * (2 - z x) ^ j) -
            w x * z x ^ (k+1) * (2 - z x) ^ j := by
        funext x
        rw [pow_succ, pow_succ]
        ring
      rw [he]
      refine ⟨(hi.const_mul 2).sub hi', ?_⟩
      rw [integral_sub (hi.const_mul 2) hi', integral_const_mul, hz, hz']
      simp
  intro n hn
  simpa only [liftPhase, mul_pow, mul_assoc] using aux n n hn

def phase (t : ℝ) := Complex.exp (↑(t * (1/2048)) * I)
def flat (t : ℝ) := liftPhase (liftPhase (liftPhase (phase t)))
def wave (N : ℕ) (t : ℝ) := ((flat t) ^ N).re

theorem flat_eq (t : ℝ) : flat t = 1 - (phase t - 1) ^ 8 := by
  unfold flat liftPhase
  ring

theorem wave_lower (N : ℕ) (hN : N ≤ 2200) (t : ℝ) (ht : |t| ≤ 256) :
    1/2 ≤ wave N t := by
  have hx : ‖(↑(t * (1/2048)) : ℂ) * I‖ ≤ 1/8 := by
    rw [norm_mul, norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
      abs_of_pos (show (0 : ℝ) < 1/2048 by norm_num)]
    linarith
  have hz : ‖phase t - 1‖ ≤ 1/4 :=
    (Complex.norm_exp_sub_one_le (hx.trans (by norm_num))).trans (by linarith)
  have hf : ‖flat t - 1‖ ≤ 1/65536 := by
    rw [flat_eq, sub_right_comm, sub_self, zero_sub, norm_neg, norm_pow]
    exact (pow_le_pow_left₀ (norm_nonneg _) hz 8).trans (by norm_num)
  have err (n : ℕ) (hn : n ≤ 2200) : ‖flat t ^ n - 1‖ ≤ (n : ℝ) / 32768 := by
    induction n with
    | zero => simp
    | succ n ih =>
      have he := ih (by omega)
      have hb : (n : ℝ) ≤ 2200 := by exact_mod_cast (show n ≤ 2200 by omega)
      have hp : ‖flat t ^ n‖ ≤ 2 := by
        have hh := norm_add_le (flat t ^ n - 1) 1
        rw [sub_add_cancel, norm_one] at hh
        linarith
      rw [pow_succ, show flat t ^ n * flat t - 1 =
          flat t ^ n * (flat t - 1) + (flat t ^ n - 1) by ring]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Nat.cast_succ]
      linarith [mul_le_mul hp hf (norm_nonneg _) (by norm_num)]
  have h := (abs_le.mp ((Complex.abs_re_le_norm _).trans (err N hN))).1
  rw [Complex.sub_re, Complex.one_re] at h
  have hb : (N : ℝ) ≤ 2200 := by exact_mod_cast hN
  unfold wave
  linarith

theorem wave_bound (N : ℕ) (t : ℝ) : |wave N t| ≤ 257 ^ N := by
  have hp : ‖phase t - 1‖ ≤ 2 := by
    refine (norm_sub_le _ _).trans ?_
    rw [phase, Complex.norm_exp_ofReal_mul_I, norm_one]
    norm_num
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_pow]
  apply pow_le_pow_left₀ (norm_nonneg _)
  rw [flat_eq]
  refine (norm_sub_le _ _).trans ?_
  rw [norm_one, norm_pow]
  linarith [pow_le_pow_left₀ (norm_nonneg _) hp 8]

/-- Pair the polynomial with the log profile, using closed support at every power. -/
theorem wave_zero (g : WeilCompactSmoothGV1) (r a : ℝ) (hw : HalfWidthAt g r a)
    (hle : 2*r ≤ 21/20) (N : ℕ) (hN : 2200 ≤ N) :
    Integrable (fun ξ => wave N (2*Real.pi*ξ) * Nr g (2*Real.pi*ξ)) ∧
    (∫ ξ, wave N (2*Real.pi*ξ) * Nr g (2*Real.pi*ξ)) = 0 := by
  let T : ℝ → ℝ := fun ξ => 2*Real.pi*ξ
  let w : ℝ → ℂ := fun ξ => (Nr g (T ξ) : ℂ)
  have h : Missing w (fun ξ => phase (T ξ)) 2200 := by
    intro n hn
    have hn' : (2200 : ℝ) ≤ n := by exact_mod_cast hn
    have hs := Gm_tsupport g r a hw
    have hc := Gm_contDiff g
    let L : ℝ := n * (1/2048 : ℝ)
    have he : (fun ξ => w ξ * phase (T ξ) ^ n) = fun ξ =>
        (Complex.normSq (𝓕 (Gm g) ξ) : ℂ) *
          ((2 * Real.pi * I * ξ)^0 * Complex.exp (↑(2*Real.pi*ξ*L) * I)) := by
      funext ξ
      simp only [w, T, Nr_eq, two_pi_div, phase, ← Complex.exp_nat_mul, pow_zero, one_mul]
      unfold L
      push_cast
      ring_nf
    rw [he]
    exact ⟨RHKreinCertificateV1.column_integrable _ hc _ _ (RHKreinClosedV1.padded hs zero_lt_one) 0 L,
      RHKreinClosedV1.column_closed _ hc _ _ hs 0 L (by unfold L; linarith)⟩
  have hz : Missing w (fun ξ => flat (T ξ)) 2200 := h.lift.lift.lift
  obtain ⟨hi, hi0⟩ := hz N hN
  have he : (fun ξ => wave N (2*Real.pi*ξ) * Nr g (2*Real.pi*ξ)) =
      fun ξ => RCLike.re (w ξ * flat (T ξ) ^ N) := by
    funext ξ
    change _ = (w ξ * flat (T ξ) ^ N).re
    rw [show w ξ = (Nr g (T ξ) : ℂ) from rfl, Complex.re_ofReal_mul, mul_comm]
    rfl
  rw [he]
  refine ⟨hi.re, ?_⟩
  rw [integral_re hi, hi0, map_zero]

open RHKreinL105TailV1 RHKreinL105CheckerV1 RHKreinL105DataV1
open RHKreinL105TMV1 RHKreinPrimeSymbolV1 RHKreinSymbolIntegrationV1
open L105SignedTail

/-- Retain 1/100 of the moment weight by moving the signed cutoff to 256. -/
theorem signed_floor (t : ℝ) (ht : 256 ≤ t) : Wt t * (1/100) ≤ Fcert t := by
  have ht0 : 0 < t := by linarith
  have hk : (2682/1000 : ℝ) ≤ symbol t := by
    have h : (2682 / 1000 : ℝ) ≤ (kappa 120 256 245 : ℝ) := by
      have q : 2682 / 1000 ≤ kappa 120 256 245 := by decide +kernel
      have r := (Rat.cast_le (K := ℝ)).mpr q
      push_cast at r
      exact r
    exact h.trans (symbol_tail 120 256 245 t (by norm_num) (by norm_num; linarith))
  have hW : t^4 ≤ (t^2 + 1/4)^2 := by nlinarith [sq_nonneg t]
  have hl : 2672/1000 ≤ symbol t - 1/100 := by linarith
  have hWk : t^4 * (2672/1000) ≤ (t^2 + 1/4)^2 * (symbol t - 1/100) :=
    mul_le_mul hW hl (by norm_num) (by positivity)
  have hd : (dq 4 : ℝ) ≤ 2672/1000 := by
    have q : dq 4 ≤ 2672/1000 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at r
    exact r
  have hn : 400 * (absSum cqList : ℝ) ≤ (2672/1000 - (dq 4 : ℝ)) * 256^6 + 7400 * 256^4 := by
    have q : 400 * absSum cqList ≤ (2672/1000 - dq 4) * 256^6 + 7400 * 256^4 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at r
    exact r
  have he : 400 * (absSum cqList : ℝ) / t^2 ≤ (2672/1000 - (dq 4 : ℝ)) * t^4 + 7400 * t^2 := by
    rw [div_le_iff₀ (by positivity : 0 < t^2)]
    calc
      _ ≤ (2672/1000 - (dq 4 : ℝ)) * 256^6 + 7400 * 256^4 := hn
      _ ≤ (2672/1000 - (dq 4 : ℝ)) * t^6 + 7400 * t^4 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 6) (sub_nonneg.mpr hd))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 4) (by norm_num))
      _ = _ := by ring
  unfold Wt Fcert
  have h100 : 100 ≤ t := by linarith
  linarith only [hWk, he, delta_lower t h100, hat_lower t ht0]

theorem floor_abs (t : ℝ) (h : 256 ≤ |t|) : Wt t * (1/100) ≤ Fcert t := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht] at h
    exact signed_floor _ h
  rw [abs_of_nonpos ht] at h
  simpa only [Wt, neg_sq, Fcert_even] using signed_floor _ h

/-- The scalar absorbs the worst possible real part of the correction. -/
def margin (N : ℕ) : ℝ := 1 / (100 * (1 + 2 * (257 : ℝ) ^ N))

theorem margin_pos (N : ℕ) : 0 < margin N := by
  unfold margin
  positivity

def correction (N : ℕ) (t : ℝ) := 2 * margin N * wave N t - margin N

/-- Certify the corrected symbol at each frequency before integrating. -/
theorem shifted_floor (N : ℕ) (hn : N ≤ 2200) (t : ℝ) (ht : 0 ≤ Fcert t) :
    0 ≤ Fcert t + Wt t * correction N t := by
  have hw : 0 ≤ Wt t := by unfold Wt; positivity
  have hm := margin_pos N
  unfold correction
  rcases le_total |t| 256 with h | h
  · apply add_nonneg ht
    exact mul_nonneg hw (by nlinarith [wave_lower N hn t h])
  have eq : margin N * (1 + 2 * 257^N) = 1/100 := by
    unfold margin
    have hp : 0 < (1 + 2 * (257 : ℝ)^N) := by positivity
    field_simp
  have hl : -(1/100) ≤ 2 * margin N * wave N t - margin N := by
    linarith only [eq, mul_le_mul_of_nonneg_left (abs_le.mp (wave_bound N t)).1 hm.le]
  linarith only [mul_le_mul_of_nonneg_left hl hw, floor_abs t h]

open RHKreinL105BridgeV1 RHKreinHatAtV1
open RHWindowL105ClosedV1

theorem corrected_integral (g : WeilCompactSmoothGV1) (r a : ℝ) (hw : HalfWidthAt g r a)
    (hle : 2*r ≤ 21/20) (N : ℕ) (hN : 2200 ≤ N) :
    Integrable (fun ξ => correction N (2*Real.pi*ξ) * Nr g (2*Real.pi*ξ)) ∧
    (∫ ξ, correction N (2*Real.pi*ξ) * Nr g (2*Real.pi*ξ)) =
       -(margin N * (1/(2*Real.pi) * ∫ t, Nr g t)) := by
  have hi : Integrable (fun t => Nr g t) := by simpa using cosNr_integrable g 0
  have hi' := hi.comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
  obtain ⟨hwI, hw0⟩ := wave_zero g r a hw hle N hN
  have he : (fun ξ => correction N (2*Real.pi*ξ) * Nr g (2*Real.pi*ξ)) =
      fun ξ => (2 * margin N) * (wave N (2*Real.pi*ξ) * Nr g (2*Real.pi*ξ)) -
        margin N * Nr g (2*Real.pi*ξ) := by
    funext ξ
    unfold correction
    ring
  rw [he]
  refine ⟨(hwI.const_mul _).sub (hi'.const_mul _), ?_⟩
  rw [integral_sub (hwI.const_mul _) (hi'.const_mul _), integral_const_mul, hw0,
    integral_const_mul, integral_two_pi (Nr g), mul_zero, zero_sub]

/-- In a closed log window the same fixed constant works for every admissible packet. -/
theorem coercive (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g)
    (r a : ℝ) (hr : 0 ≤ r) (hw : HalfWidthAt g r a) (hle : 2 * r ≤ 21 / 20) :
    margin 2200 * (1 / (2 * Real.pi) * ∫ t, Nr g t) ≤
      (∑' rho : RiemannNontrivialZeroIndexV2,
        WeilZeroIndexSummandV1 (WeilAutocorrelationV1 g) rho).re := by
  let N : ℕ := 2200
  obtain ⟨G, hc, hs, hNr⟩ := Nr_factor g r a hr hw hm
  have hn (ξ : ℝ) : Nr g (2 * Real.pi * ξ) =
      Wt (2 * Real.pi * ξ) * Complex.normSq (𝓕 G ξ) := by rw [hNr, two_pi_div]
  let T : ℝ → ℝ := fun ξ => 2 * Real.pi * ξ
  let S : ℝ → ℝ := fun ξ => Wt (T ξ) * (Scert (T ξ) + correction N (T ξ))
  let F : ℝ → ℝ := fun ξ => Fcert (T ξ) + Wt (T ξ) * correction N (T ξ)
  have he (ξ : ℝ) : S ξ * Complex.normSq (𝓕 G ξ) =
      Scert (T ξ) * Nr g (T ξ) + correction N (T ξ) * Nr g (T ξ) := by
    unfold S T
    rw [hn]
    ring
  have his := (scertNr_integrable g).comp_mul_left' (show 2 * Real.pi ≠ 0 by positivity)
  obtain ⟨hic, hic0⟩ := corrected_integral g r a hw hle N le_rfl
  have hi : Integrable (fun ξ => S ξ * Complex.normSq (𝓕 G ξ)) :=
    (his.add hic).congr (Filter.Eventually.of_forall fun ξ => (he ξ).symm)
  have key := RHKreinClosedV1.erase_corrections G hc _ _ hs (21 / 20) (by linarith)
    F S Hcol
    (fun i => continuous_const.mul (hatAt_continuous (uAt i)))
    (fun i => (hatAt_integrable (uAt i)).const_mul _)
    (fun i => ((hatAt_fourier_integrable (uAt i)).const_mul ((cAt i : ℝ) : ℂ)).congr
      (Filter.Eventually.of_forall fun ξ => (fourier_const_mul' (hatAt (uAt i)) _ ξ).symm))
    (fun i u hu => by
      unfold Hcol
      rw [hatAt_zero (uAt i) (by unfold uAt; linarith [Nat.cast_nonneg (α := ℝ) i.val]), mul_zero])
    dB jB hi (by
      intro ξ
      unfold F S T
      rw [fourier_symbol]
      ring)
  have hnn (t : ℝ) : 0 ≤ Fcert t := by
    have h : 0 ≤ Fcert |t| := by
      rcases le_or_gt |t| 3000 with h | h
      · exact RHKreinL105AllV1.fcert_finite _ (by simp) (by simpa using h)
      · exact RHKreinL105TailV1.tail_nonneg 120 256 3000 RHKreinL105AllV1.tail_check _
          (by push_cast; exact h.le)
    rcases le_total 0 t with ht | ht
    · rwa [abs_of_nonneg ht] at h
    · rwa [abs_of_nonpos ht, RHKreinL105TailV1.Fcert_even] at h
  have h0 : 0 ≤ ∫ ξ, F ξ * Complex.normSq (𝓕 G ξ) := integral_nonneg fun ξ =>
    mul_nonneg (shifted_floor N le_rfl (T ξ) (hnn _)) (normSq_nonneg _)
  rw [key] at h0
  simp_rw [he] at h0
  unfold T at h0
  rw [integral_add his hic, hic0, integral_two_pi (fun t => Scert t * Nr g t),
    ← sub_eq_add_neg] at h0
  rw [zero_quadratic_eq_scert g hm r a hw (by linarith [Real.log_three_gt_d9])]
  exact sub_nonneg.mp h0

/-- The same margin on the arithmetic side, with the log profile in physical space. -/
theorem arithmetic_bound (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g)
    (r a : ℝ) (hr : 0 ≤ r) (hw : HalfWidthAt g r a) (hle : 2 * r ≤ 21 / 20) :
    (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re ≤
      -(margin 2200 * ∫ u : ℝ, ‖Gm g u‖ ^ 2) := by
  rw [WeilAutocorrelationExplicitFormulaV10.autocorrelation_explicit_formula_v10 g hm,
    Complex.neg_re, ← RHPlancherelPacketV1.energy_eq_L2 g r a hw]
  exact neg_le_neg (coercive g hm r a hr hw hle)

/-- The arithmetic sign is strict for a nonzero packet, including at the endpoint. -/
theorem arithmetic_strict (g : WeilCompactSmoothGV1) (hm : WeilMomentConditionsV1 g)
    (r a : ℝ) (hr : 0 ≤ r) (hw : HalfWidthAt g r a) (hle : 2 * r ≤ 21 / 20)
    (hg : g.1 ≠ 0) : (WeilExplicitRightSideV1 (WeilAutocorrelationV1 g)).re < 0 := by
  obtain ⟨x, hx⟩ : ∃ x, g.1 x ≠ 0 := by
    by_contra! he
    exact hg (funext he)
  have hxpos : 0 < x := g.2.2.2 (subset_tsupport g.1 hx)
  have hu : Gm g (-Real.log x) ≠ 0 := by
    unfold Gm
    rw [neg_neg, Real.exp_log hxpos]
    exact mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.exp_pos _).ne') hx
  have hc : Continuous (fun u => ‖Gm g u‖ ^ 2) := (Gm_contDiff g).continuous.norm.pow 2
  have hs : HasCompactSupport (fun u => ‖Gm g u‖ ^ 2) := by
    apply HasCompactSupport.of_support_subset_isCompact
      (isCompact_Icc (a := -a-r) (b := -a+r))
    intro u h
    apply Gm_tsupport g r a hw
    apply subset_tsupport
    change Gm g u ≠ 0
    intro hz
    exact h (by simp [hz])
  have hi : 0 < ∫ u : ℝ, ‖Gm g u‖ ^ 2 :=
    hc.integral_pos_of_hasCompactSupport_nonneg_nonzero hs (fun u => sq_nonneg _)
      (x := -Real.log x) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu))
  exact (arithmetic_bound g hm r a hr hw hle).trans_lt
    (neg_neg_of_pos (mul_pos (margin_pos 2200) hi))

#print axioms wave_zero
#print axioms signed_floor
#print axioms margin_pos
#print axioms coercive
#print axioms arithmetic_bound
#print axioms arithmetic_strict
end AEGIS.L105Filter
