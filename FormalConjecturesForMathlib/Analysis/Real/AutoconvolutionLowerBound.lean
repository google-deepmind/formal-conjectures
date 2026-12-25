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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Group.LIntegral
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lower Bound on the Sidon Autoconvolution Constant via Positive Tent Mixtures

This file establishes an elementary, purely piecewise-linear method for proving unconditional
lower bounds on the autoconvolution constant
$$C_{1a} = \sup \left\{ C \in \mathbb{R} \;\middle|\; \forall f \ge 0,\; f \in L^2(\mathbb{R}),\;
  C \left(\int_{-1/4}^{1/4} f(x)\,dx\right)^2
  \le \sup_{t \in [-1/2, 1/2]} \int_{\mathbb{R}} f(t - x) f(x)\,dx \right\}.$$

The proof avoids Fourier transforms, transcendental kernels, and second-derivative curvature
estimates. Given a nonnegative linear combination $K(t) = \sum_\ell c_\ell \Lambda_{a_\ell}(t)$
of tent functions $\Lambda_a(t) = \max(0, 1 - |t|/a)$ with grid-aligned widths $a_\ell = m_\ell/(2P)$
and discrete point-mass weights $r_0, \dots, r_P \ge 0$ on $x_j = -1/4 + j/(2P)$:
1. By Fubini's theorem alone, $\|f * \tilde{f}\|_2^2 = \|f * f\|_2^2 \le M$ when
   $f$ is supported on $[-1/4, 1/4]$, $\int f = 1$, and $g = f * f \le M$.
2. Expanding $\frac{1}{a} \int_{\mathbb{R}} \left(\int_z^{z+a} f_e - \sum_j r_j \mathbf{1}_{[z,z+a]}(x_j)\right)^2 dz \ge 0$
   yields $\int K \cdot (f_e * f_e) \ge 2 \min_i \Phi(x_i) - \sum_{i,j} r_i r_j K(x_i - x_j)$,
   exact without discretization error because $\Phi(x) = \sum_j r_j K(x - x_j)$ is affine on each
   grid interval $[x_i, x_{i+1}]$.
3. Combining $f_e * f_e = \frac{1}{2}(g_e + h)$, $\int K g \le M \int K$, and Cauchy-Schwarz on
   $\int (K - \bar{K})(h - 1)$ reduces $C \le C_{1a}$ to a pure natural-number certificate checked
   directly in Lean's kernel without `native_decide`.
-/

@[expose] public section

open MeasureTheory Set

namespace AutoconvolutionLowerBound

section TentKernel

/-- Distance between two natural numbers: `|i - j|`. -/
def natDist (i j : ℕ) : ℕ := (i - j) + (j - i)

lemma natDist_of_le {i j : ℕ} (h : i ≤ j) : natDist i j = j - i := by
  unfold natDist; omega

lemma natDist_of_ge {i j : ℕ} (h : j ≤ i) : natDist i j = i - j := by
  unfold natDist; omega

/-- The symmetric tent (triangle) kernel of half-width `a`: `max 0 (1 - |t| / a)`. -/
noncomputable def tent (a t : ℝ) : ℝ := max 0 (1 - |t| / a)

lemma tent_nonneg (a t : ℝ) : 0 ≤ tent a t := le_max_left _ _

lemma tent_even (a t : ℝ) : tent a (-t) = tent a t := by
  simp [tent, abs_neg]

lemma tent_eq_zero_of_le {a t : ℝ} (ha : 0 < a) (ht : a ≤ |t|) : tent a t = 0 := by
  unfold tent
  apply max_eq_left
  have : 1 ≤ |t| / a := (one_le_div ha).mpr ht
  linarith

lemma tent_le_one {a t : ℝ} (ha : 0 < a) : tent a t ≤ 1 := by
  unfold tent
  apply max_le zero_le_one
  have : 0 ≤ |t| / a := div_nonneg (abs_nonneg t) ha.le
  linarith

lemma continuous_tent (a : ℝ) : Continuous (tent a) :=
  continuous_const.max (continuous_const.sub (continuous_abs.div_const a))

lemma measurable_tent (a : ℝ) : Measurable (tent a) :=
  (continuous_tent a).measurable

/-- Interval-overlap representation of the tent kernel:
`∫ z, 1_{[z, z+a]}(x) * 1_{[z, z+a]}(y) = a * tent a (x - y)`. -/
lemma tent_eq_indicator_integral {a : ℝ} (ha : 0 < a) (x y : ℝ) :
    (∫ z : ℝ, (Icc z (z + a)).indicator (1 : ℝ → ℝ) x *
      (Icc z (z + a)).indicator (1 : ℝ → ℝ) y) = a * tent a (x - y) := by
  have hfun : (fun z : ℝ => (Icc z (z + a)).indicator (1 : ℝ → ℝ) x *
      (Icc z (z + a)).indicator (1 : ℝ → ℝ) y) =
      (Icc (max x y - a) (min x y)).indicator (1 : ℝ → ℝ) := by
    ext z
    by_cases h : z ∈ Icc (max x y - a) (min x y)
    · rw [indicator_of_mem h, Pi.one_apply]
      have hx : x ∈ Icc z (z + a) :=
        ⟨le_trans h.2 (min_le_left x y), by linarith [h.1, le_max_left x y]⟩
      have hy : y ∈ Icc z (z + a) :=
        ⟨le_trans h.2 (min_le_right x y), by linarith [h.1, le_max_right x y]⟩
      simp [indicator_of_mem hx, indicator_of_mem hy]
    · rw [indicator_of_notMem h]
      by_cases hx : x ∈ Icc z (z + a)
      · by_cases hy : y ∈ Icc z (z + a)
        · exfalso; apply h
          exact ⟨by linarith [max_le hx.2 hy.2], le_min hx.1 hy.1⟩
        · simp [indicator_of_notMem hy]
      · simp [indicator_of_notMem hx]
  rw [hfun, integral_indicator_one measurableSet_Icc, Measure.real, Real.volume_Icc,
    ENNReal.toReal_ofReal']
  have habs : max x y - min x y = |x - y| := by
    rcases le_total x y with hxy | hyx
    · rw [max_eq_right hxy, min_eq_left hxy, abs_of_nonpos (sub_nonpos.mpr hxy)]; ring
    · rw [max_eq_left hyx, min_eq_right hyx, abs_of_nonneg (sub_nonneg.mpr hyx)]
  have hsub : min x y - (max x y - a) = a - |x - y| := by linarith
  rw [hsub, max_comm, tent, mul_max_of_nonneg _ _ ha.le, mul_zero]
  congr 1
  field_simp [ha.ne']

/-- Exact integral of a tent kernel supported inside `[-1/2, 1/2]`. -/
lemma integral_tent {a : ℝ} (ha : 0 < a) (ha2 : a ≤ 1 / 2) :
    ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tent a t = a := by
  have heq : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tent a t = ∫ t in (-a)..a, tent a t := by
    rw [intervalIntegral.integral_of_le (by linarith : -a ≤ a),
      setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases ht : t ∈ Icc (-a) a
    · have ht' : t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [indicator_of_mem ht', indicator_of_mem ht]
    · by_cases ht' : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht', indicator_of_notMem ht]
        apply tent_eq_zero_of_le ha
        rw [mem_Icc, not_and_or, not_le, not_le] at ht
        rcases ht with h1 | h2
        · rw [abs_of_neg (by linarith)]; linarith
        · rw [abs_of_pos (by linarith)]; linarith
      · rw [indicator_of_notMem ht', indicator_of_notMem ht]
  rw [heq]
  have hsplit : ∫ t in (-a)..a, tent a t =
      (∫ t in (-a)..0, tent a t) + ∫ t in (0 : ℝ)..a, tent a t :=
    (intervalIntegral.integral_add_adjacent_intervals
      ((continuous_tent a).intervalIntegrable _ _)
      ((continuous_tent a).intervalIntegrable _ _)).symm
  rw [hsplit]
  have hleft : ∫ t in (-a)..0, tent a t = ∫ t in (0 : ℝ)..a, tent a t := by
    have := intervalIntegral.integral_comp_neg (f := tent a) (a := (0 : ℝ)) (b := a)
    simp only [neg_zero, tent_even] at this
    exact this.symm
  rw [hleft, ← two_mul]
  have hpos : ∫ t in (0 : ℝ)..a, tent a t = ∫ t in (0 : ℝ)..a, (1 - a⁻¹ * t ^ 1) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le ha.le] at ht
    dsimp only
    unfold tent
    rw [abs_of_nonneg ht.1, pow_one, inv_mul_eq_div]
    exact max_eq_right (by have : t / a ≤ 1 := (div_le_one ha).mpr ht.2; linarith)
  have hlin : IntervalIntegrable (fun t : ℝ => a⁻¹ * t ^ 1) volume 0 a :=
    (continuous_const.mul (continuous_pow 1)).intervalIntegrable _ _
  rw [hpos, intervalIntegral.integral_sub intervalIntegrable_const hlin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul, integral_pow]
  simp only [sub_zero, smul_eq_mul, mul_one, zero_pow (by norm_num : 2 ≠ 0)]
  field_simp [ha.ne']
  ring

/-- Exact inner product of two tent kernels supported inside `[-1/2, 1/2]`. -/
lemma integral_tent_mul_tent {a b : ℝ} (ha : 0 < a) (hb : 0 < b) (ha2 : a ≤ 1 / 2)
    (hb2 : b ≤ 1 / 2) :
    ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tent a t * tent b t =
      min a b * (1 - min a b / (3 * max a b)) := by
  suffices hle : ∀ {x y : ℝ}, 0 < x → x ≤ y → y ≤ 1 / 2 →
      ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tent x t * tent y t = x * (1 - x / (3 * y)) by
    rcases le_total a b with hab | hba
    · rw [min_eq_left hab, max_eq_right hab]; exact hle ha hab hb2
    · rw [min_eq_right hba, max_eq_left hba]
      have hcomm : (fun t => tent a t * tent b t) = (fun t => tent b t * tent a t) := by
        ext t; ring
      rw [hcomm]; exact hle hb hba ha2
  intro x y hx hxy hy2
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  have heq : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tent x t * tent y t =
      ∫ t in (-x)..x, tent x t * tent y t := by
    rw [intervalIntegral.integral_of_le (by linarith : -x ≤ x),
      setIntegral_congr_set Ioc_ae_eq_Icc,
      ← integral_indicator measurableSet_Icc, ← integral_indicator measurableSet_Icc]
    congr 1; ext t
    by_cases ht : t ∈ Icc (-x) x
    · have ht' : t ∈ Icc (-1 / 2 : ℝ) (1 / 2) := ⟨by linarith [ht.1], by linarith [ht.2]⟩
      rw [indicator_of_mem ht', indicator_of_mem ht]
    · by_cases ht' : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht', indicator_of_notMem ht]
        have hx0 : tent x t = 0 := by
          apply tent_eq_zero_of_le hx
          rw [mem_Icc, not_and_or, not_le, not_le] at ht
          rcases ht with h1 | h2
          · rw [abs_of_neg (by linarith)]; linarith
          · rw [abs_of_pos (by linarith)]; linarith
        simp [hx0]
      · rw [indicator_of_notMem ht', indicator_of_notMem ht]
  rw [heq]
  have hcont : Continuous (fun t => tent x t * tent y t) :=
    (continuous_tent x).mul (continuous_tent y)
  have hsplit : ∫ t in (-x)..x, tent x t * tent y t =
      (∫ t in (-x)..0, tent x t * tent y t) + ∫ t in (0 : ℝ)..x, tent x t * tent y t :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hleft : ∫ t in (-x)..0, tent x t * tent y t = ∫ t in (0 : ℝ)..x, tent x t * tent y t := by
    have := intervalIntegral.integral_comp_neg (f := fun t => tent x t * tent y t)
      (a := (0 : ℝ)) (b := x)
    simp only [neg_zero, tent_even] at this
    exact this.symm
  rw [hleft, ← two_mul]
  have hpos : ∫ t in (0 : ℝ)..x, tent x t * tent y t =
      ∫ t in (0 : ℝ)..x, (1 - (1 / x + 1 / y) * t ^ 1 + (1 / (x * y)) * t ^ 2) := by
    apply intervalIntegral.integral_congr
    intro t ht
    rw [uIcc_of_le hx.le] at ht
    dsimp only
    have htx : tent x t = 1 - t / x := by
      unfold tent; rw [abs_of_nonneg ht.1]
      exact max_eq_right (by have : t / x ≤ 1 := (div_le_one hx).mpr ht.2; linarith)
    have hty : tent y t = 1 - t / y := by
      unfold tent; rw [abs_of_nonneg ht.1]
      exact max_eq_right (by have : t / y ≤ 1 := (div_le_one hy).mpr (le_trans ht.2 hxy); linarith)
    rw [htx, hty, pow_one]
    field_simp [hx.ne', hy.ne']
    ring
  rw [hpos]
  have hlin : IntervalIntegrable (fun t : ℝ => (1 / x + 1 / y) * t ^ 1) volume 0 x :=
    (continuous_const.mul (continuous_pow 1)).intervalIntegrable _ _
  have h1 : IntervalIntegrable (fun t : ℝ => 1 - (1 / x + 1 / y) * t ^ 1) volume 0 x :=
    intervalIntegrable_const.sub hlin
  have h2 : IntervalIntegrable (fun t : ℝ => (1 / (x * y)) * t ^ 2) volume 0 x :=
    (continuous_const.mul (continuous_pow 2)).intervalIntegrable _ _
  rw [intervalIntegral.integral_add h1 h2,
    intervalIntegral.integral_sub intervalIntegrable_const hlin,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_const_mul, integral_pow, integral_pow]
  simp only [sub_zero, smul_eq_mul, mul_one, zero_pow (by norm_num : 2 ≠ 0),
    zero_pow (by norm_num : 3 ≠ 0)]
  field_simp [hx.ne', hy.ne']
  ring

/-- Grid knot position `x_i = -1/4 + i / (2P)`. -/
noncomputable def knot (P i : ℕ) : ℝ := -1 / 4 + (i : ℝ) / (2 * (P : ℝ))

/-- On each grid interval `[knot P i, knot P (i + 1)]`, every grid-aligned tent
`x ↦ tent (m / (2P)) (x - knot P j)` is affine. -/
lemma tent_affine_on_grid {P m i j : ℕ} (hP : 0 < P) (hm : 0 < m) {t : ℝ}
    (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    let h : ℝ := 1 / (2 * (P : ℝ))
    let a : ℝ := (m : ℝ) * h
    let x : ℝ := (1 - t) * knot P i + t * knot P (i + 1)
    tent a (x - knot P j) =
      (1 - t) * tent a (knot P i - knot P j) + t * tent a (knot P (i + 1) - knot P j) := by
  intro h a x
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hh : 0 < h := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have ha : 0 < a := mul_pos hm_pos hh
  have hx_eq : x = knot P i + t * h := by
    simp only [x, knot, h, Nat.cast_add, Nat.cast_one]
    field_simp [hP_pos.ne']
    ring
  have hki1 : knot P (i + 1) = knot P i + h := by
    simp only [knot, h, Nat.cast_add, Nat.cast_one]
    field_simp [hP_pos.ne']
    ring
  have hdiff_i : knot P i - knot P j = ((i : ℝ) - (j : ℝ)) * h := by
    simp only [knot, h]; ring
  have hdiff_i1 : knot P (i + 1) - knot P j = (((i : ℝ) + 1) - (j : ℝ)) * h := by
    rw [hki1]; linarith [hdiff_i]
  have hdiff_x : x - knot P j = (((i : ℝ) + t) - (j : ℝ)) * h := by
    rw [hx_eq]; linarith [hdiff_i]
  rcases le_or_gt (i + 1) j with hij | hij
  · have hij_r : (i : ℝ) + 1 ≤ (j : ℝ) := by exact_mod_cast hij
    have hax : |x - knot P j| = ((j : ℝ) - (i : ℝ) - t) * h := by
      rw [hdiff_x, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)]; ring
    have hai : |knot P i - knot P j| = ((j : ℝ) - (i : ℝ)) * h := by
      rw [hdiff_i, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)]; ring
    have hai1 : |knot P (i + 1) - knot P j| = ((j : ℝ) - (i : ℝ) - 1) * h := by
      rw [hdiff_i1, abs_of_nonpos (mul_nonpos_of_nonpos_of_nonneg (by linarith) hh.le)]; ring
    rcases le_or_gt (j - i) m with hjm | hjm
    · have hjm_r : (j : ℝ) - (i : ℝ) ≤ (m : ℝ) := by
        have : j ≤ i + m := by omega
        have : (j : ℝ) ≤ (i : ℝ) + (m : ℝ) := by exact_mod_cast this
        linarith
      have h1 : tent a (x - knot P j) = 1 - ((j : ℝ) - (i : ℝ) - t) / (m : ℝ) := by
        unfold tent; rw [hax]
        have hdiv : ((j : ℝ) - (i : ℝ) - t) * h / a = ((j : ℝ) - (i : ℝ) - t) / (m : ℝ) := by
          simp only [a]; field_simp [hh.ne', hm_pos.ne']
        rw [hdiv]
        exact max_eq_right (by have : ((j : ℝ) - (i : ℝ) - t) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr (by linarith); linarith)
      have h2 : tent a (knot P i - knot P j) = 1 - ((j : ℝ) - (i : ℝ)) / (m : ℝ) := by
        unfold tent; rw [hai]
        have hdiv : ((j : ℝ) - (i : ℝ)) * h / a = ((j : ℝ) - (i : ℝ)) / (m : ℝ) := by
          simp only [a]; field_simp [hh.ne', hm_pos.ne']
        rw [hdiv]
        exact max_eq_right (by have : ((j : ℝ) - (i : ℝ)) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr hjm_r; linarith)
      have h3 : tent a (knot P (i + 1) - knot P j) = 1 - ((j : ℝ) - (i : ℝ) - 1) / (m : ℝ) := by
        unfold tent; rw [hai1]
        have hdiv : ((j : ℝ) - (i : ℝ) - 1) * h / a = ((j : ℝ) - (i : ℝ) - 1) / (m : ℝ) := by
          simp only [a]; field_simp [hh.ne', hm_pos.ne']
        rw [hdiv]
        exact max_eq_right (by have : ((j : ℝ) - (i : ℝ) - 1) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr (by linarith); linarith)
      rw [h1, h2, h3]; ring
    · have hjm_r : (m : ℝ) ≤ (j : ℝ) - (i : ℝ) - 1 := by
        have : i + 1 + m ≤ j := by omega
        have : (i : ℝ) + 1 + (m : ℝ) ≤ (j : ℝ) := by exact_mod_cast this
        linarith
      rw [tent_eq_zero_of_le ha (by rw [hax]; exact mul_le_mul_of_nonneg_right (by linarith) hh.le),
        tent_eq_zero_of_le ha (by rw [hai]; exact mul_le_mul_of_nonneg_right (by linarith) hh.le),
        tent_eq_zero_of_le ha (by rw [hai1]; exact mul_le_mul_of_nonneg_right hjm_r hh.le)]
      ring
  · have hji_r : (j : ℝ) ≤ (i : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hij
    have hax : |x - knot P j| = ((i : ℝ) - (j : ℝ) + t) * h := by
      rw [hdiff_x, abs_of_nonneg (mul_nonneg (by linarith) hh.le)]; ring
    have hai : |knot P i - knot P j| = ((i : ℝ) - (j : ℝ)) * h := by
      rw [hdiff_i, abs_of_nonneg (mul_nonneg (by linarith) hh.le)]
    have hai1 : |knot P (i + 1) - knot P j| = ((i : ℝ) - (j : ℝ) + 1) * h := by
      rw [hdiff_i1, abs_of_nonneg (mul_nonneg (by linarith) hh.le)]; ring
    rcases le_or_gt (i + 1 - j) m with him | him
    · have him_r : (i : ℝ) - (j : ℝ) + 1 ≤ (m : ℝ) := by
        have : i + 1 ≤ j + m := by omega
        have : (i : ℝ) + 1 ≤ (j : ℝ) + (m : ℝ) := by exact_mod_cast this
        linarith
      have h1 : tent a (x - knot P j) = 1 - ((i : ℝ) - (j : ℝ) + t) / (m : ℝ) := by
        unfold tent; rw [hax]
        have hdiv : ((i : ℝ) - (j : ℝ) + t) * h / a = ((i : ℝ) - (j : ℝ) + t) / (m : ℝ) := by
          simp only [a]; field_simp [hh.ne', hm_pos.ne']
        rw [hdiv]
        exact max_eq_right (by have : ((i : ℝ) - (j : ℝ) + t) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr (by linarith); linarith)
      have h2 : tent a (knot P i - knot P j) = 1 - ((i : ℝ) - (j : ℝ)) / (m : ℝ) := by
        unfold tent; rw [hai]
        have hdiv : ((i : ℝ) - (j : ℝ)) * h / a = ((i : ℝ) - (j : ℝ)) / (m : ℝ) := by
          simp only [a]; field_simp [hh.ne', hm_pos.ne']
        rw [hdiv]
        exact max_eq_right (by have : ((i : ℝ) - (j : ℝ)) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr (by linarith); linarith)
      have h3 : tent a (knot P (i + 1) - knot P j) = 1 - ((i : ℝ) - (j : ℝ) + 1) / (m : ℝ) := by
        unfold tent; rw [hai1]
        have hdiv : ((i : ℝ) - (j : ℝ) + 1) * h / a = ((i : ℝ) - (j : ℝ) + 1) / (m : ℝ) := by
          simp only [a]; field_simp [hh.ne', hm_pos.ne']
        rw [hdiv]
        exact max_eq_right (by have : ((i : ℝ) - (j : ℝ) + 1) / (m : ℝ) ≤ 1 :=
          (div_le_one hm_pos).mpr him_r; linarith)
      rw [h1, h2, h3]; ring
    · have him_r : (m : ℝ) ≤ (i : ℝ) - (j : ℝ) := by
        have : j + m ≤ i := by omega
        have : (j : ℝ) + (m : ℝ) ≤ (i : ℝ) := by exact_mod_cast this
        linarith
      rw [tent_eq_zero_of_le ha (by rw [hax]; exact mul_le_mul_of_nonneg_right (by linarith) hh.le),
        tent_eq_zero_of_le ha (by rw [hai]; exact mul_le_mul_of_nonneg_right him_r hh.le),
        tent_eq_zero_of_le ha (by rw [hai1]; exact mul_le_mul_of_nonneg_right (by linarith) hh.le)]
      ring

/-- Exact evaluation of a scaled tent at grid knot differences. -/
lemma scaled_tent_at_knots {P m ct i j : ℕ} (hP : 0 < P) (hm : 0 < m) :
    ((ct * m : ℕ) : ℝ) * tent ((m : ℝ) / (2 * (P : ℝ))) (knot P i - knot P j) =
      ((ct * (m - natDist i j) : ℕ) : ℝ) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hdist : |knot P i - knot P j| = (natDist i j : ℝ) / (2 * (P : ℝ)) := by
    unfold knot
    have hsub : -1 / 4 + (i : ℝ) / (2 * (P : ℝ)) - (-1 / 4 + (j : ℝ) / (2 * (P : ℝ))) =
        ((i : ℝ) - (j : ℝ)) / (2 * (P : ℝ)) := by ring
    rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (P : ℝ))]
    congr 1
    rcases le_total i j with hij | hji
    · rw [natDist_of_le hij, Nat.cast_sub hij,
        abs_of_nonpos (sub_nonpos.mpr (Nat.cast_le.mpr hij))]; ring
    · rw [natDist_of_ge hji, Nat.cast_sub hji,
        abs_of_nonneg (sub_nonneg.mpr (Nat.cast_le.mpr hji))]
  unfold tent
  rw [hdist]
  have hdiv : ((natDist i j : ℝ) / (2 * (P : ℝ))) / ((m : ℝ) / (2 * (P : ℝ))) =
      (natDist i j : ℝ) / (m : ℝ) := by
    field_simp [hP_pos.ne', hm_pos.ne']
  rw [hdiv]
  rcases le_or_gt (natDist i j) m with hd | hd
  · have hdr : (natDist i j : ℝ) ≤ (m : ℝ) := Nat.cast_le.mpr hd
    rw [max_eq_right (by have : (natDist i j : ℝ) / (m : ℝ) ≤ 1 :=
      (div_le_one hm_pos).mpr hdr; linarith),
      Nat.cast_mul, Nat.cast_mul, Nat.cast_sub hd]
    field_simp [hm_pos.ne']
  · have hdr : (m : ℝ) < (natDist i j : ℝ) := Nat.cast_lt.mpr hd
    have hsub0 : m - natDist i j = 0 := Nat.sub_eq_zero_of_le hd.le
    rw [max_eq_left (by have : 1 ≤ (natDist i j : ℝ) / (m : ℝ) :=
      (one_le_div hm_pos).mpr hdr.le; linarith), hsub0]
    simp

end TentKernel

section MeasureIdentities

/-- Elementary Cauchy-Schwarz inequality via the discriminant of `λ ↦ ∫ (u + λ * v)^2 ≥ 0`. -/
lemma sq_integral_mul_le {s : Set ℝ} {u v : ℝ → ℝ}
    (hu2 : IntegrableOn (fun t => u t ^ 2) s volume)
    (hv2 : IntegrableOn (fun t => v t ^ 2) s volume)
    (huv : IntegrableOn (fun t => u t * v t) s volume) :
    (∫ t in s, u t * v t) ^ 2 ≤ (∫ t in s, u t ^ 2) * (∫ t in s, v t ^ 2) := by
  set A := ∫ t in s, u t ^ 2
  set B := ∫ t in s, u t * v t
  set C := ∫ t in s, v t ^ 2
  have hquad : ∀ lam : ℝ, 0 ≤ A + 2 * B * lam + C * lam ^ 2 := by
    intro lam
    have hnonneg : 0 ≤ ∫ t in s, (u t + lam * v t) ^ 2 :=
      integral_nonneg fun t => sq_nonneg _
    have hexp : (fun t => (u t + lam * v t) ^ 2) =
        fun t => (u t ^ 2 + (2 * lam) * (u t * v t)) + lam ^ 2 * v t ^ 2 := by
      ext t; ring
    have h1 : IntegrableOn (fun t => (2 * lam) * (u t * v t)) s volume := huv.const_mul _
    have h2 : IntegrableOn (fun t => lam ^ 2 * v t ^ 2) s volume := hv2.const_mul _
    have h12 : IntegrableOn (fun t => u t ^ 2 + (2 * lam) * (u t * v t)) s volume := hu2.add h1
    have h3 : ∫ t in s, (u t + lam * v t) ^ 2 = A + 2 * B * lam + C * lam ^ 2 := by
      rw [hexp, integral_add h12 h2, integral_add hu2 h1, integral_const_mul, integral_const_mul]
      ring
    linarith
  have hC : 0 ≤ C := integral_nonneg fun t => sq_nonneg _
  rcases hC.eq_or_lt with hC0 | hCpos
  · rw [← hC0, mul_zero]
    have hB0 : B = 0 := by
      by_contra hne
      have h1 := hquad (-(A + 1) / (2 * B))
      rw [← hC0, zero_mul, add_zero] at h1
      have : 2 * B * (-(A + 1) / (2 * B)) = -(A + 1) := by field_simp [hne]
      linarith
    rw [hB0]; norm_num
  · have h1 := hquad (-B / C)
    have hsimp : 2 * B * (-B / C) + C * (-B / C) ^ 2 = -(B ^ 2 / C) := by
      field_simp [hCpos.ne']; ring
    rw [add_assoc, hsimp] at h1
    have h2 : B ^ 2 / C ≤ A := by linarith
    exact (div_le_iff₀ hCpos).mp h2

/-- Fubini-only `L²` Plancherel identity for measurable nonnegative functions:
`∫⁻ t, (f * f̃)(t)² = ∫⁻ s, (f * f)(s)²` via Tonelli's theorem and `t ↦ x + u - s`. -/
lemma lintegral_sq_autocorr_eq_autoconv {F : ℝ → ENNReal} (hF : Measurable F) :
    ∫⁻ t : ℝ, (∫⁻ x : ℝ, F x * F (x - t)) * (∫⁻ u : ℝ, F u * F (u - t)) =
    ∫⁻ s : ℝ, (∫⁻ x : ℝ, F (s - x) * F x) * (∫⁻ u : ℝ, F (s - u) * F u) := by
  have hL : ∫⁻ t : ℝ, (∫⁻ x : ℝ, F x * F (x - t)) * (∫⁻ u : ℝ, F u * F (u - t)) =
      ∫⁻ x : ℝ, ∫⁻ u : ℝ, F x * F u * (∫⁻ t : ℝ, F (x - t) * F (u - t)) := by
    have h1 : ∀ t : ℝ, (∫⁻ x : ℝ, F x * F (x - t)) * (∫⁻ u : ℝ, F u * F (u - t)) =
        ∫⁻ x : ℝ, ∫⁻ u : ℝ, F x * F u * (F (x - t) * F (u - t)) := by
      intro t
      have hm : Measurable (fun x => F x * F (x - t)) :=
        hF.mul (hF.comp (measurable_id.sub measurable_const))
      rw [← lintegral_mul_const _ hm]
      congr 1; ext x
      rw [← lintegral_const_mul _ hm]
      congr 1; ext u; ring
    simp_rw [h1]
    have htxu : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        F p.1.2 * F p.2 * (F (p.1.2 - p.1.1) * F (p.2 - p.1.1))) :=
      ((hF.comp (measurable_snd.comp measurable_fst)).mul (hF.comp measurable_snd)).mul
        ((hF.comp ((measurable_snd.comp measurable_fst).sub
          (measurable_fst.comp measurable_fst))).mul
         (hF.comp (measurable_snd.sub (measurable_fst.comp measurable_fst))))
    rw [lintegral_lintegral_swap htxu.lintegral_prod_right'.aemeasurable]
    congr 1; ext x
    have htu : Measurable (fun p : ℝ × ℝ => F x * F p.2 * (F (x - p.1) * F (p.2 - p.1))) :=
      (measurable_const.mul (hF.comp measurable_snd)).mul
        ((hF.comp (measurable_const.sub measurable_fst)).mul
         (hF.comp (measurable_snd.sub measurable_fst)))
    rw [lintegral_lintegral_swap htu.aemeasurable]
    congr 1; ext u
    have hmt : Measurable (fun t => F (x - t) * F (u - t)) :=
      (hF.comp (measurable_const.sub measurable_id)).mul
        (hF.comp (measurable_const.sub measurable_id))
    rw [lintegral_const_mul _ hmt]
  have hR : ∫⁻ s : ℝ, (∫⁻ x : ℝ, F (s - x) * F x) * (∫⁻ u : ℝ, F (s - u) * F u) =
      ∫⁻ x : ℝ, ∫⁻ u : ℝ, F x * F u * (∫⁻ s : ℝ, F (s - u) * F (s - x)) := by
    have h1 : ∀ s : ℝ, (∫⁻ x : ℝ, F (s - x) * F x) * (∫⁻ u : ℝ, F (s - u) * F u) =
        ∫⁻ x : ℝ, ∫⁻ u : ℝ, F x * F u * (F (s - u) * F (s - x)) := by
      intro s
      have hm : Measurable (fun x => F (s - x) * F x) :=
        (hF.comp (measurable_const.sub measurable_id)).mul hF
      rw [← lintegral_mul_const _ hm]
      congr 1; ext x
      rw [← lintegral_const_mul _ hm]
      congr 1; ext u; ring
    simp_rw [h1]
    have hsxu : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        F p.1.2 * F p.2 * (F (p.1.1 - p.2) * F (p.1.1 - p.1.2))) :=
      ((hF.comp (measurable_snd.comp measurable_fst)).mul (hF.comp measurable_snd)).mul
        ((hF.comp ((measurable_fst.comp measurable_fst).sub measurable_snd)).mul
         (hF.comp ((measurable_fst.comp measurable_fst).sub
          (measurable_snd.comp measurable_fst))))
    rw [lintegral_lintegral_swap hsxu.lintegral_prod_right'.aemeasurable]
    congr 1; ext x
    have hsu : Measurable (fun p : ℝ × ℝ => F x * F p.2 * (F (p.1 - p.2) * F (p.1 - x))) :=
      (measurable_const.mul (hF.comp measurable_snd)).mul
        ((hF.comp (measurable_fst.sub measurable_snd)).mul
         (hF.comp (measurable_fst.sub measurable_const)))
    rw [lintegral_lintegral_swap hsu.aemeasurable]
    congr 1; ext u
    have hms : Measurable (fun s => F (s - u) * F (s - x)) :=
      (hF.comp (measurable_id.sub measurable_const)).mul
        (hF.comp (measurable_id.sub measurable_const))
    rw [lintegral_const_mul _ hms]
  rw [hL, hR]
  congr 1; ext x; congr 1; ext u; congr 1
  have hsub := lintegral_sub_left_eq_self (μ := volume)
    (fun s => F (x - s) * F (u - s)) (x + u)
  rw [← hsub]
  congr 1; ext s
  have hx : x - (x + u - s) = s - u := by ring
  have hu : u - (x + u - s) = s - x := by ring
  rw [hx, hu]

/-- Helper: measurable function bounded by `B` and vanishing outside `Icc a b` is integrable. -/
lemma integrable_of_bounded_support {φ : ℝ → ℝ} (a b B : ℝ)
    (hmeas : AEStronglyMeasurable φ volume)
    (hbound : ∀ x, |φ x| ≤ B) (hsupp : ∀ x, x ∉ Icc a b → φ x = 0) :
    Integrable φ volume := by
  have hdom : Integrable ((Icc a b).indicator (fun _ => B)) volume :=
    (integrable_indicator_iff (s := Icc a b) measurableSet_Icc).mpr
      (integrableOn_const (hs := (isCompact_Icc (a := a) (b := b)).measure_lt_top.ne))
  refine Integrable.mono' hdom hmeas ?_
  filter_upwards with x
  by_cases hx : x ∈ Icc a b
  · rw [indicator_of_mem hx, Real.norm_eq_abs]; exact hbound x
  · rw [indicator_of_notMem hx, hsupp x hx, norm_zero]

/-- Positive-definite single-tent potential inequality via
`∫ z, (∫ x ∈ [z, z+a], fe x - ∑ j, r j * 1_{[z,z+a]}(x_j))² ≥ 0`. -/
lemma tent_potential_ineq_single {P : ℕ} {a : ℝ} (ha : 0 < a)
    {fe : ℝ → ℝ} (hfe_meas : Measurable fe) (hfe_nonneg : ∀ x, 0 ≤ fe x)
    (hfe_int : Integrable fe volume)
    (hfe_supp : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → fe x = 0)
    (r : ℕ → ℝ) (hr_nonneg : ∀ j, 0 ≤ r j) :
    2 * ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, tent a (x - knot P j) * fe x) -
      ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
        r i * r j * tent a (knot P i - knot P j) ≤
      ∫ x : ℝ, ∫ y : ℝ, tent a (x - y) * (fe x * fe y) := by
  let ind (z x : ℝ) : ℝ := (Icc z (z + a)).indicator (1 : ℝ → ℝ) x
  let If (z : ℝ) : ℝ := ∫ x : ℝ, ind z x * fe x
  let Ir (z : ℝ) : ℝ := ∑ j ∈ Finset.range (P + 1), r j * ind z (knot P j)
  have hind_meas : Measurable (fun p : ℝ × ℝ => ind p.1 p.2) := by
    have hset : MeasurableSet {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + a} :=
      (measurableSet_le measurable_fst measurable_snd).inter
        (measurableSet_le measurable_snd (measurable_fst.add measurable_const))
    have heq : (fun p : ℝ × ℝ => ind p.1 p.2) =
        {p : ℝ × ℝ | p.1 ≤ p.2 ∧ p.2 ≤ p.1 + a}.indicator (fun _ => (1 : ℝ)) := by
      ext ⟨z, x⟩; simp [ind, indicator, mem_Icc]
    rw [heq]
    exact measurable_const.indicator hset
  have hind_nonneg : ∀ z x, 0 ≤ ind z x := fun z x =>
    indicator_nonneg (fun _ _ => zero_le_one) x
  have hind_le_one : ∀ z x, ind z x ≤ 1 := fun z x => by
    by_cases h : x ∈ Icc z (z + a) <;> simp [ind, h]
  have hind_int_x : ∀ z, Integrable (fun x => ind z x * fe x) volume := fun z =>
    hfe_int.mono' ((hind_meas.comp (measurable_const.prodMk measurable_id)).mul hfe_meas).aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (hind_nonneg z x) (hfe_nonneg x))]
        nlinarith [hind_le_one z x, hfe_nonneg x])
  have hIf_meas : AEStronglyMeasurable If volume :=
    ((hind_meas.mul (hfe_meas.comp measurable_snd)).aestronglyMeasurable).integral_prod_right'
  have hIf_nonneg : ∀ z, 0 ≤ If z := fun z =>
    integral_nonneg fun x => mul_nonneg (hind_nonneg z x) (hfe_nonneg x)
  have hIf_le : ∀ z, If z ≤ ∫ x, fe x := fun z =>
    integral_mono (hind_int_x z) hfe_int fun x => by nlinarith [hind_le_one z x, hfe_nonneg x]
  have hIf_supp : ∀ z, z ∉ Icc (-1 / 4 - a) (1 / 4) → If z = 0 := by
    intro z hz
    have hzero : ∀ x, ind z x * fe x = 0 := by
      intro x
      by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
      · have hxz : x ∉ Icc z (z + a) := by
          intro hmem; apply hz
          exact ⟨by linarith [hx.1, hmem.2], by linarith [hx.2, hmem.1]⟩
        simp [ind, hxz]
      · simp [hfe_supp x hx]
    simp [If, hzero]
  have hIr_meas_single : ∀ j, Measurable (fun z => ind z (knot P j)) := fun j =>
    hind_meas.comp (measurable_id.prodMk measurable_const)
  have hIr_meas : Measurable Ir :=
    Finset.measurable_sum _ fun j _ => measurable_const.mul (hIr_meas_single j)
  have hIr_nonneg : ∀ z, 0 ≤ Ir z := fun z =>
    Finset.sum_nonneg fun j _ => mul_nonneg (hr_nonneg j) (hind_nonneg z _)
  have hIr_le : ∀ z, Ir z ≤ ∑ j ∈ Finset.range (P + 1), r j := fun z =>
    Finset.sum_le_sum fun j _ => by nlinarith [hind_le_one z (knot P j), hr_nonneg j]
  have hknot_mem : ∀ j ∈ Finset.range (P + 1), knot P j ∈ Icc (-1 / 4 : ℝ) (1 / 4) := by
    intro j hj
    rw [Finset.mem_range] at hj
    unfold knot
    by_cases hP : P = 0
    · subst hP; simp; norm_num
    · have hPpos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hP)
      have hjP : (j : ℝ) ≤ (P : ℝ) := by exact_mod_cast Nat.le_of_lt_succ hj
      constructor
      · have : 0 ≤ (j : ℝ) / (2 * (P : ℝ)) := by positivity
        linarith
      · have : (j : ℝ) / (2 * (P : ℝ)) ≤ 1 / 2 := by
          rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
          linarith
        linarith
  have hIr_supp : ∀ z, z ∉ Icc (-1 / 4 - a) (1 / 4) → Ir z = 0 := by
    intro z hz
    apply Finset.sum_eq_zero
    intro j hj
    have hkj := hknot_mem j hj
    have hnot : knot P j ∉ Icc z (z + a) := by
      intro hmem; apply hz
      exact ⟨by linarith [hkj.1, hmem.2], by linarith [hkj.2, hmem.1]⟩
    simp [ind, hnot]
  have hMIf : 0 ≤ ∫ x, fe x := integral_nonneg hfe_nonneg
  have hMIr : 0 ≤ ∑ j ∈ Finset.range (P + 1), r j := Finset.sum_nonneg fun j _ => hr_nonneg j
  have hIf2_int : Integrable (fun z => If z ^ 2) volume :=
    integrable_of_bounded_support (-1 / 4 - a) (1 / 4) ((∫ x, fe x) ^ 2) (hIf_meas.pow 2)
      (fun z => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hIf_nonneg z, hIf_le z])
      (fun z hz => by simp [hIf_supp z hz])
  have hIr2_int : Integrable (fun z => Ir z ^ 2) volume :=
    integrable_of_bounded_support (-1 / 4 - a) (1 / 4) ((∑ j ∈ Finset.range (P + 1), r j) ^ 2)
      (hIr_meas.pow_const 2).aestronglyMeasurable
      (fun z => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hIr_nonneg z, hIr_le z])
      (fun z hz => by simp [hIr_supp z hz])
  have hIfIr_int : Integrable (fun z => If z * Ir z) volume :=
    integrable_of_bounded_support (-1 / 4 - a) (1 / 4)
      ((∫ x, fe x) * (∑ j ∈ Finset.range (P + 1), r j))
      (hIf_meas.mul hIr_meas.aestronglyMeasurable)
      (fun z => by
        rw [abs_of_nonneg (mul_nonneg (hIf_nonneg z) (hIr_nonneg z))]
        exact mul_le_mul (hIf_le z) (hIr_le z) (hIr_nonneg z) hMIf)
      (fun z hz => by simp [hIf_supp z hz])
  have hsq : 0 ≤ ∫ z, (If z ^ 2 - 2 * (If z * Ir z)) + Ir z ^ 2 := by
    refine integral_nonneg fun z => ?_
    have : (If z ^ 2 - 2 * (If z * Ir z)) + Ir z ^ 2 = (If z - Ir z) ^ 2 := by ring
    rw [this]; exact sq_nonneg _
  have h2IfIr : Integrable (fun z => 2 * (If z * Ir z)) volume := hIfIr_int.const_mul 2
  have hsub1 : Integrable (fun z => If z ^ 2 - 2 * (If z * Ir z)) volume := hIf2_int.sub h2IfIr
  rw [integral_add hsub1 hIr2_int, integral_sub hIf2_int h2IfIr, integral_const_mul] at hsq
  -- Shared ENNReal indicator-overlap lemma
  let F (x : ℝ) : ENNReal := ENNReal.ofReal (fe x)
  let I_en (z x : ℝ) : ENNReal := ENNReal.ofReal (ind z x)
  have hFm : Measurable F := hfe_meas.ennreal_ofReal
  have hIm : Measurable (fun p : ℝ × ℝ => I_en p.1 p.2) := hind_meas.ennreal_ofReal
  have hIf_en : ∀ z, ENNReal.ofReal (If z) = ∫⁻ x, I_en z x * F x := by
    intro z
    simp only [If]
    rw [ofReal_integral_eq_lintegral_ofReal (hind_int_x z)
      (ae_of_all _ fun x => mul_nonneg (hind_nonneg z x) (hfe_nonneg x))]
    congr 1; ext x; exact ENNReal.ofReal_mul (hind_nonneg z x)
  have hind_prod_int : ∀ x y : ℝ, Integrable (fun z => ind z x * ind z y) volume := fun x y =>
    integrable_of_bounded_support (x - a) x 1
      (((hind_meas.comp (measurable_id.prodMk measurable_const)).mul
        (hind_meas.comp (measurable_id.prodMk measurable_const))).aestronglyMeasurable)
      (fun z => by
        rw [abs_of_nonneg (mul_nonneg (hind_nonneg z x) (hind_nonneg z y))]
        exact mul_le_one₀ (hind_le_one z x) (hind_nonneg z y) (hind_le_one z y))
      (fun z (hz : z ∉ Icc (x - a) x) => by
        have hx : x ∉ Icc z (z + a) := fun h => hz ⟨by linarith [h.2], h.1⟩
        simp [ind, hx])
  have hint_ind : ∀ x y : ℝ, ∫⁻ z, I_en z x * I_en z y = ENNReal.ofReal (a * tent a (x - y)) := by
    intro x y
    rw [← tent_eq_indicator_integral ha x y,
      ofReal_integral_eq_lintegral_ofReal (hind_prod_int x y)
        (ae_of_all _ fun z => mul_nonneg (hind_nonneg z x) (hind_nonneg z y))]
    congr 1; ext z; exact (ENNReal.ofReal_mul (hind_nonneg z x)).symm
  -- Term 1
  have hT1 : ∫ z, If z ^ 2 = a * ∫ x, ∫ y, tent a (x - y) * (fe x * fe y) := by
    have hL1 : ∫⁻ z, ENNReal.ofReal (If z ^ 2) =
        ∫⁻ x, ∫⁻ y, ENNReal.ofReal (a * tent a (x - y) * (fe x * fe y)) := by
      have hsq_en : ∀ z, ENNReal.ofReal (If z ^ 2) =
          ∫⁻ x, ∫⁻ y, (I_en z x * I_en z y) * (F x * F y) := by
        intro z
        rw [sq, ENNReal.ofReal_mul (hIf_nonneg z), hIf_en z]
        have hmx : Measurable (fun x => I_en z x * F x) :=
          (hIm.comp (measurable_const.prodMk measurable_id)).mul hFm
        rw [← lintegral_mul_const _ hmx]
        congr 1; ext x
        rw [← lintegral_const_mul _ hmx]
        congr 1; ext y; ring
      simp_rw [hsq_en]
      have h3m : Measurable (fun p : (ℝ × ℝ) × ℝ =>
          (I_en p.1.1 p.1.2 * I_en p.1.1 p.2) * (F p.1.2 * F p.2)) :=
        ((hIm.comp ((measurable_fst.comp measurable_fst).prodMk
          (measurable_snd.comp measurable_fst))).mul
         (hIm.comp ((measurable_fst.comp measurable_fst).prodMk measurable_snd))).mul
        ((hFm.comp (measurable_snd.comp measurable_fst)).mul (hFm.comp measurable_snd))
      rw [lintegral_lintegral_swap h3m.lintegral_prod_right'.aemeasurable]
      congr 1; ext x
      have h2m : Measurable (fun p : ℝ × ℝ => (I_en p.1 x * I_en p.1 p.2) * (F x * F p.2)) :=
        ((hIm.comp (measurable_fst.prodMk measurable_const)).mul
         (hIm.comp (measurable_fst.prodMk measurable_snd))).mul
        (measurable_const.mul (hFm.comp measurable_snd))
      rw [lintegral_lintegral_swap h2m.aemeasurable]
      congr 1; ext y
      have hmz : Measurable (fun z => I_en z x * I_en z y) :=
        (hIm.comp (measurable_id.prodMk measurable_const)).mul
          (hIm.comp (measurable_id.prodMk measurable_const))
      rw [lintegral_mul_const _ hmz, hint_ind x y, ← ENNReal.ofReal_mul (hfe_nonneg x),
        ← ENNReal.ofReal_mul (mul_nonneg ha.le (tent_nonneg a (x - y)))]
    have hRHS_inner_int : ∀ x, Integrable (fun y => a * tent a (x - y) * (fe x * fe y)) volume := by
      intro x
      refine (hfe_int.const_mul (a * fe x)).mono' ?_ ?_
      · exact ((measurable_const.mul ((measurable_tent a).comp
          (measurable_const.sub measurable_id))).mul (measurable_const.mul hfe_meas)).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (mul_nonneg ha.le (tent_nonneg a (x - y)))
            (mul_nonneg (hfe_nonneg x) (hfe_nonneg y)))]
        rw [mul_assoc a (fe x) (fe y)]
        exact mul_le_mul_of_nonneg_right
          (mul_le_of_le_one_right ha.le (tent_le_one ha))
          (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
    have hRHS_outer_int : Integrable (fun x => ∫ y, a * tent a (x - y) * (fe x * fe y)) volume := by
      refine (hfe_int.const_mul (a * ∫ y, fe y)).mono' ?_ ?_
      · exact (((measurable_const.mul ((measurable_tent a).comp
          (measurable_fst.sub measurable_snd))).mul
          ((hfe_meas.comp measurable_fst).mul (hfe_meas.comp measurable_snd))).aestronglyMeasurable).integral_prod_right'
      · filter_upwards with x
        have hnn : 0 ≤ ∫ y, a * tent a (x - y) * (fe x * fe y) :=
          integral_nonneg fun y => mul_nonneg (mul_nonneg ha.le (tent_nonneg a (x - y)))
            (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ∫ y, a * tent a (x - y) * (fe x * fe y)
            ≤ ∫ y, (a * fe x) * fe y :=
              integral_mono (hRHS_inner_int x) (hfe_int.const_mul _) fun y => by
                rw [mul_assoc a (fe x) (fe y)]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right ha.le (tent_le_one ha))
                  (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
          _ = a * (∫ y, fe y) * fe x := by rw [integral_const_mul]; ring
    have hEq_en : ENNReal.ofReal (∫ z, If z ^ 2) =
        ENNReal.ofReal (∫ x, ∫ y, a * tent a (x - y) * (fe x * fe y)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hIf2_int (ae_of_all _ fun z => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hRHS_outer_int
          (ae_of_all _ fun x => integral_nonneg fun y =>
            mul_nonneg (mul_nonneg ha.le (tent_nonneg a (x - y)))
              (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))), hL1]
      congr 1; ext x
      exact (ofReal_integral_eq_lintegral_ofReal (hRHS_inner_int x)
        (ae_of_all _ fun y => mul_nonneg (mul_nonneg ha.le (tent_nonneg a (x - y)))
          (mul_nonneg (hfe_nonneg x) (hfe_nonneg y)))).symm
    have hEq := (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun z => sq_nonneg _)
      (integral_nonneg fun x => integral_nonneg fun y =>
        mul_nonneg (mul_nonneg ha.le (tent_nonneg a (x - y)))
          (mul_nonneg (hfe_nonneg x) (hfe_nonneg y)))).mp hEq_en
    rw [hEq]
    have hpull : (fun x => ∫ y, a * tent a (x - y) * (fe x * fe y)) =
        fun x => a * ∫ y, tent a (x - y) * (fe x * fe y) := by
      ext x; rw [← integral_const_mul]; congr 1; ext y; ring
    rw [hpull, integral_const_mul]
  -- Term 2
  have hT2 : ∫ z, If z * Ir z =
      a * ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, tent a (x - knot P j) * fe x) := by
    have hexp : (fun z => If z * Ir z) =
        fun z => ∑ j ∈ Finset.range (P + 1), r j * (ind z (knot P j) * If z) := by
      ext z; simp only [Ir, Finset.mul_sum]; congr 1; ext j; ring
    have hLHS_int : ∀ j, Integrable (fun z => ind z (knot P j) * If z) volume := fun j =>
      integrable_of_bounded_support (-1 / 4 - a) (1 / 4) (∫ x, fe x)
        ((hIr_meas_single j).aestronglyMeasurable.mul hIf_meas)
        (fun z => by
          rw [abs_of_nonneg (mul_nonneg (hind_nonneg z _) (hIf_nonneg z))]
          nlinarith [hind_le_one z (knot P j), hIf_nonneg z, hIf_le z])
        (fun z hz => by simp [hIf_supp z hz])
    rw [hexp, integral_finsetSum _ fun j _ => (hLHS_int j).const_mul (r j), Finset.mul_sum]
    congr 1; ext j
    rw [integral_const_mul]
    have hsingle : ∫ z, ind z (knot P j) * If z = a * ∫ x, tent a (x - knot P j) * fe x := by
      have hL2 : ∫⁻ z, ENNReal.ofReal (ind z (knot P j) * If z) =
          ∫⁻ x, ENNReal.ofReal (a * tent a (x - knot P j) * fe x) := by
        have hstep : ∀ z, ENNReal.ofReal (ind z (knot P j) * If z) =
            ∫⁻ x, (I_en z (knot P j) * I_en z x) * F x := by
          intro z
          have hmx : Measurable (fun x => I_en z x * F x) :=
            (hIm.comp (measurable_const.prodMk measurable_id)).mul hFm
          rw [ENNReal.ofReal_mul (hind_nonneg z _), hIf_en z, ← lintegral_const_mul _ hmx]
          congr 1; ext x; ring
        simp_rw [hstep]
        have hm2 : Measurable (fun p : ℝ × ℝ =>
            (I_en p.1 (knot P j) * I_en p.1 p.2) * F p.2) :=
          ((hIm.comp (measurable_fst.prodMk measurable_const)).mul
           (hIm.comp (measurable_fst.prodMk measurable_snd))).mul (hFm.comp measurable_snd)
        rw [lintegral_lintegral_swap hm2.aemeasurable]
        congr 1; ext x
        have hmz : Measurable (fun z => I_en z (knot P j) * I_en z x) :=
          (hIm.comp (measurable_id.prodMk measurable_const)).mul
            (hIm.comp (measurable_id.prodMk measurable_const))
        rw [lintegral_mul_const _ hmz, hint_ind (knot P j) x]
        have hsymm : tent a (knot P j - x) = tent a (x - knot P j) := by
          rw [← tent_even]; congr 1; ring
        rw [hsymm, ← ENNReal.ofReal_mul (mul_nonneg ha.le (tent_nonneg a (x - knot P j)))]
      have hRHS_int : Integrable (fun x => a * tent a (x - knot P j) * fe x) volume := by
        refine (hfe_int.const_mul a).mono' ?_ ?_
        · exact ((measurable_const.mul ((measurable_tent a).comp
            (measurable_id.sub measurable_const))).mul hfe_meas).aestronglyMeasurable
        · filter_upwards with x
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (mul_nonneg ha.le (tent_nonneg a _)) (hfe_nonneg x))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right ha.le (tent_le_one ha)) (hfe_nonneg x)
      have hEq_en : ENNReal.ofReal (∫ z, ind z (knot P j) * If z) =
          ENNReal.ofReal (∫ x, a * tent a (x - knot P j) * fe x) := by
        rw [ofReal_integral_eq_lintegral_ofReal (hLHS_int j)
          (ae_of_all _ fun z => mul_nonneg (hind_nonneg z _) (hIf_nonneg z)),
          ofReal_integral_eq_lintegral_ofReal hRHS_int
          (ae_of_all _ fun x => mul_nonneg (mul_nonneg ha.le (tent_nonneg a _)) (hfe_nonneg x)),
          hL2]
      have hEq := (ENNReal.ofReal_eq_ofReal_iff
        (integral_nonneg fun z => mul_nonneg (hind_nonneg z _) (hIf_nonneg z))
        (integral_nonneg fun x => mul_nonneg (mul_nonneg ha.le (tent_nonneg a _)) (hfe_nonneg x))).mp hEq_en
      rw [hEq]
      have hpull : (fun x => a * tent a (x - knot P j) * fe x) =
          fun x => a * (tent a (x - knot P j) * fe x) := by ext x; ring
      rw [hpull, integral_const_mul]
    rw [hsingle]; ring
  -- Term 3
  have hT3 : ∫ z, Ir z ^ 2 = a * ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
      r i * r j * tent a (knot P i - knot P j) := by
    have hexp : (fun z => Ir z ^ 2) = fun z => ∑ i ∈ Finset.range (P + 1),
        ∑ j ∈ Finset.range (P + 1), (r i * r j) * (ind z (knot P i) * ind z (knot P j)) := by
      ext z; simp only [Ir, sq, Finset.sum_mul, Finset.mul_sum]
      congr 1; ext i; congr 1; ext j; ring
    rw [hexp, integral_finsetSum]
    · rw [Finset.mul_sum]
      congr 1; ext i
      rw [integral_finsetSum, Finset.mul_sum]
      · congr 1; ext j
        rw [integral_const_mul, tent_eq_indicator_integral ha (knot P i) (knot P j)]
        ring
      · intro j _; exact (hind_prod_int (knot P i) (knot P j)).const_mul _
    · intro i _; exact integrable_finsetSum _ fun j _ => (hind_prod_int (knot P i) (knot P j)).const_mul _
  rw [hT1, hT2, hT3] at hsq
  nlinarith

end MeasureIdentities

section MasterTheorem

/-- Pure natural-number evaluation of the tent mixture at grid distance `d`. -/
def kVal (tents : List (ℕ × ℕ)) (d : ℕ) : ℕ :=
  (tents.map fun p => p.2 * (p.1 - d)).sum

/-- Real-valued positive tent mixture kernel corresponding to `tents` on grid `P`. -/
noncomputable def tentKernel (P : ℕ) (tents : List (ℕ × ℕ)) (t : ℝ) : ℝ :=
  (tents.map fun p => ((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t).sum

lemma tentKernel_nonneg (P : ℕ) (tents : List (ℕ × ℕ)) (t : ℝ) :
    0 ≤ tentKernel P tents t := by
  unfold tentKernel
  exact List.sum_nonneg fun x hx => by
    rcases List.mem_map.mp hx with ⟨p, _, rfl⟩
    exact mul_nonneg (Nat.cast_nonneg _) (tent_nonneg _ _)

lemma tentKernel_even (P : ℕ) (tents : List (ℕ × ℕ)) (t : ℝ) :
    tentKernel P tents (-t) = tentKernel P tents t := by
  unfold tentKernel
  congr 1
  exact List.map_congr_left fun p _ => by rw [tent_even]

lemma continuous_tentKernel (P : ℕ) (tents : List (ℕ × ℕ)) :
    Continuous (tentKernel P tents) := by
  induction tents with
  | nil =>
    have h0 : tentKernel P [] = fun _ => 0 := by ext t; simp [tentKernel]
    rw [h0]; exact continuous_const
  | cons p ps ih =>
    have hfun : tentKernel P (p :: ps) =
        fun t => ((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t + tentKernel P ps t := by
      ext t; simp [tentKernel]
    rw [hfun]
    exact (continuous_const.mul (continuous_tent _)).add ih

lemma tentKernel_le_sum (P : ℕ) (hP : 0 < P) (tents : List (ℕ × ℕ))
    (hm_pos : ∀ p ∈ tents, 0 < p.1) (t : ℝ) :
    tentKernel P tents t ≤ (((tents.map fun p => p.2 * p.1).sum : ℕ) : ℝ) := by
  induction tents with
  | nil => simp [tentKernel]
  | cons p ps ih =>
    simp only [tentKernel, List.map_cons, List.sum_cons, Nat.cast_add]
    have hp := hm_pos p (by simp)
    have ha : 0 < (p.1 : ℝ) / (2 * (P : ℝ)) := by
      have : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
      have : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp
      positivity
    have hle : ((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t ≤
        ((p.2 * p.1 : ℕ) : ℝ) := by
      nlinarith [tent_le_one (t := t) ha, Nat.cast_nonneg (α := ℝ) (p.2 * p.1)]
    have ih' := ih fun q hq => hm_pos q (by simp [hq])
    dsimp only [tentKernel] at ih'
    linarith

lemma tentKernel_at_knots {P : ℕ} (hP : 0 < P) (tents : List (ℕ × ℕ))
    (hm_pos : ∀ p ∈ tents, 0 < p.1) (i j : ℕ) :
    tentKernel P tents (knot P i - knot P j) = (kVal tents (natDist i j) : ℝ) := by
  unfold tentKernel kVal
  induction tents with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons, Nat.cast_add]
    rw [scaled_tent_at_knots hP (hm_pos p (by simp)), ih fun q hq => hm_pos q (by simp [hq])]

lemma tentKernel_affine_on_grid {P i j : ℕ} (hP : 0 < P) (tents : List (ℕ × ℕ))
    (hm_pos : ∀ p ∈ tents, 0 < p.1) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    tentKernel P tents ((1 - t) * knot P i + t * knot P (i + 1) - knot P j) =
      (1 - t) * tentKernel P tents (knot P i - knot P j) +
      t * tentKernel P tents (knot P (i + 1) - knot P j) := by
  unfold tentKernel
  induction tents with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have ha := tent_affine_on_grid (P := P) (m := p.1) (i := i) (j := j) hP
      (hm_pos p (by simp)) ht0 ht1
    dsimp only at ha
    have hdiv : (p.1 : ℝ) * (1 / (2 * (P : ℝ))) = (p.1 : ℝ) / (2 * (P : ℝ)) := by ring
    rw [hdiv] at ha
    rw [ha, ih fun q hq => hm_pos q (by simp [hq])]
    ring

/-- Exact integral `∫_{-1/2}^{1/2} K(t) dt = S1 / (2P)`. -/
lemma integral_tentKernel {P : ℕ} (hP : 0 < P) (tents : List (ℕ × ℕ))
    (hm_pos : ∀ p ∈ tents, 0 < p.1) (hm_le : ∀ p ∈ tents, p.1 ≤ P) :
    ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tentKernel P tents t =
      (((tents.map fun p => p.2 * p.1 * p.1).sum : ℕ) : ℝ) / (2 * (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  induction tents with
  | nil => simp [tentKernel]
  | cons p ps ih =>
    have hsplit : tentKernel P (p :: ps) = fun t =>
        ((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t + tentKernel P ps t := by
      ext t; simp [tentKernel]
    have hint1 : IntegrableOn (fun t => ((p.2 * p.1 : ℕ) : ℝ) *
        tent ((p.1 : ℝ) / (2 * (P : ℝ))) t) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (continuous_const.mul (continuous_tent _)).continuousOn.integrableOn_Icc
    have hint2 : IntegrableOn (tentKernel P ps) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      (continuous_tentKernel P ps).continuousOn.integrableOn_Icc
    rw [hsplit, integral_add hint1 hint2, integral_const_mul]
    have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hm_pos p (by simp))
    have ha_pos : 0 < (p.1 : ℝ) / (2 * (P : ℝ)) := by positivity
    have ha_le : (p.1 : ℝ) / (2 * (P : ℝ)) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
      have : (p.1 : ℝ) ≤ (P : ℝ) := Nat.cast_le.mpr (hm_le p (by simp))
      linarith
    rw [integral_tent ha_pos ha_le, ih (fun q hq => hm_pos q (by simp [hq]))
      (fun q hq => hm_le q (by simp [hq]))]
    simp only [List.map_cons, List.sum_cons, Nat.cast_add, Nat.cast_mul]
    field_simp [hP_pos.ne']

/-- Exact `L²` norm `∫_{-1/2}^{1/2} K(t)² dt = S2 / (6P)`. -/
def s2Nat (tents : List (ℕ × ℕ)) : ℕ :=
  (tents.map fun p => (tents.map fun q =>
    p.2 * q.2 * (min p.1 q.1) ^ 2 * (3 * max p.1 q.1 - min p.1 q.1)).sum).sum

lemma integral_tentKernel_sq {P : ℕ} (hP : 0 < P) (tents : List (ℕ × ℕ))
    (hm_pos : ∀ p ∈ tents, 0 < p.1) (hm_le : ∀ p ∈ tents, p.1 ≤ P) :
    ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tentKernel P tents t ^ 2 =
      ((s2Nat tents : ℕ) : ℝ) / (6 * (P : ℝ)) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hbilin : ∀ (L1 L2 : List (ℕ × ℕ)),
      (∀ p ∈ L1, 0 < p.1 ∧ p.1 ≤ P) → (∀ q ∈ L2, 0 < q.1 ∧ q.1 ≤ P) →
      ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), tentKernel P L1 t * tentKernel P L2 t =
        (((L1.map fun p => (L2.map fun q =>
          p.2 * q.2 * (min p.1 q.1) ^ 2 * (3 * max p.1 q.1 - min p.1 q.1)).sum).sum : ℕ) : ℝ) /
          (6 * (P : ℝ)) := by
    intro L1
    induction L1 with
    | nil => intro L2 _ _; simp [tentKernel]
    | cons p ps ih1 =>
      intro L2 hL1 hL2
      have hp := hL1 p (by simp)
      have hps : ∀ r ∈ ps, 0 < r.1 ∧ r.1 ≤ P := fun r hr => hL1 r (by simp [hr])
      have hsplit : (fun t => tentKernel P (p :: ps) t * tentKernel P L2 t) =
          fun t => (((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t) *
            tentKernel P L2 t + tentKernel P ps t * tentKernel P L2 t := by
        ext t; simp [tentKernel]; ring
      have hintA : IntegrableOn (fun t => (((p.2 * p.1 : ℕ) : ℝ) *
          tent ((p.1 : ℝ) / (2 * (P : ℝ))) t) * tentKernel P L2 t)
          (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
        ((continuous_const.mul (continuous_tent _)).mul
          (continuous_tentKernel P L2)).continuousOn.integrableOn_Icc
      have hintB : IntegrableOn (fun t => tentKernel P ps t * tentKernel P L2 t)
          (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
        ((continuous_tentKernel P ps).mul
          (continuous_tentKernel P L2)).continuousOn.integrableOn_Icc
      rw [hsplit, integral_add hintA hintB, ih1 L2 hps hL2]
      have hrow : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2),
          (((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t) * tentKernel P L2 t =
          (((L2.map fun q =>
            p.2 * q.2 * (min p.1 q.1) ^ 2 * (3 * max p.1 q.1 - min p.1 q.1)).sum : ℕ) : ℝ) /
            (6 * (P : ℝ)) := by
        clear hsplit hintA hintB
        induction L2 with
        | nil => simp [tentKernel]
        | cons q qs ih2 =>
          have hq := hL2 q (by simp)
          have hqs : ∀ r ∈ qs, 0 < r.1 ∧ r.1 ≤ P := fun r hr => hL2 r (by simp [hr])
          have hsp2 : (fun t => (((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t) *
              tentKernel P (q :: qs) t) =
              fun t => ((p.2 * p.1 : ℕ) : ℝ) * ((q.2 * q.1 : ℕ) : ℝ) *
                (tent ((p.1 : ℝ) / (2 * (P : ℝ))) t * tent ((q.1 : ℝ) / (2 * (P : ℝ))) t) +
                (((p.2 * p.1 : ℕ) : ℝ) * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t) *
                  tentKernel P qs t := by
            ext t; simp [tentKernel]; ring
          have hintC : IntegrableOn (fun t => ((p.2 * p.1 : ℕ) : ℝ) * ((q.2 * q.1 : ℕ) : ℝ) *
              (tent ((p.1 : ℝ) / (2 * (P : ℝ))) t * tent ((q.1 : ℝ) / (2 * (P : ℝ))) t))
              (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
            (continuous_const.mul ((continuous_tent _).mul
              (continuous_tent _))).continuousOn.integrableOn_Icc
          have hintD : IntegrableOn (fun t => (((p.2 * p.1 : ℕ) : ℝ) *
              tent ((p.1 : ℝ) / (2 * (P : ℝ))) t) * tentKernel P qs t)
              (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
            ((continuous_const.mul (continuous_tent _)).mul
              (continuous_tentKernel P qs)).continuousOn.integrableOn_Icc
          rw [hsp2, integral_add hintC hintD, integral_const_mul, ih2 hqs]
          have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr hp.1
          have hq_pos : (0 : ℝ) < (q.1 : ℝ) := Nat.cast_pos.mpr hq.1
          have hap : 0 < (p.1 : ℝ) / (2 * (P : ℝ)) := by positivity
          have haq : 0 < (q.1 : ℝ) / (2 * (P : ℝ)) := by positivity
          have hap2 : (p.1 : ℝ) / (2 * (P : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            linarith [Nat.cast_le (α := ℝ).mpr hp.2]
          have haq2 : (q.1 : ℝ) / (2 * (P : ℝ)) ≤ 1 / 2 := by
            rw [div_le_div_iff₀ (by positivity) (by norm_num : (0 : ℝ) < 2)]
            linarith [Nat.cast_le (α := ℝ).mpr hq.2]
          rw [integral_tent_mul_tent hap haq hap2 haq2]
          have hterm : ((p.2 * p.1 : ℕ) : ℝ) * ((q.2 * q.1 : ℕ) : ℝ) *
              (min ((p.1 : ℝ) / (2 * (P : ℝ))) ((q.1 : ℝ) / (2 * (P : ℝ))) *
                (1 - min ((p.1 : ℝ) / (2 * (P : ℝ))) ((q.1 : ℝ) / (2 * (P : ℝ))) /
                  (3 * max ((p.1 : ℝ) / (2 * (P : ℝ))) ((q.1 : ℝ) / (2 * (P : ℝ)))))) =
              ((p.2 * q.2 * (min p.1 q.1) ^ 2 * (3 * max p.1 q.1 - min p.1 q.1) : ℕ) : ℝ) /
                (6 * (P : ℝ)) := by
            have hle_mm : min p.1 q.1 ≤ 3 * max p.1 q.1 := by omega
            have hmin_div : min ((p.1 : ℝ) / (2 * (P : ℝ))) ((q.1 : ℝ) / (2 * (P : ℝ))) =
                ((min p.1 q.1 : ℕ) : ℝ) / (2 * (P : ℝ)) := by
              rcases le_total p.1 q.1 with h | h
              · rw [min_eq_left h, min_eq_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
              · rw [min_eq_right h, min_eq_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
            have hmax_div : max ((p.1 : ℝ) / (2 * (P : ℝ))) ((q.1 : ℝ) / (2 * (P : ℝ))) =
                ((max p.1 q.1 : ℕ) : ℝ) / (2 * (P : ℝ)) := by
              rcases le_total p.1 q.1 with h | h
              · rw [max_eq_right h, max_eq_right (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
              · rw [max_eq_left h, max_eq_left (div_le_div_of_nonneg_right (Nat.cast_le.mpr h) (by positivity))]
            rw [hmin_div, hmax_div]
            have hmax_pos : (0 : ℝ) < ((max p.1 q.1 : ℕ) : ℝ) :=
              Nat.cast_pos.mpr (lt_of_lt_of_le hp.1 (le_max_left _ _))
            have hprod : (p.1 : ℝ) * (q.1 : ℝ) = ((min p.1 q.1 : ℕ) : ℝ) * ((max p.1 q.1 : ℕ) : ℝ) := by
              rcases le_total p.1 q.1 with h | h
              · rw [min_eq_left h, max_eq_right h]
              · rw [min_eq_right h, max_eq_left h]; ring
            have hkey : (p.2 : ℝ) * (p.1 : ℝ) * ((q.2 : ℝ) * (q.1 : ℝ)) =
                (p.2 : ℝ) * (q.2 : ℝ) * ((min p.1 q.1 : ℕ) : ℝ) * ((max p.1 q.1 : ℕ) : ℝ) := by
              calc (p.2 : ℝ) * (p.1 : ℝ) * ((q.2 : ℝ) * (q.1 : ℝ))
                  = (p.2 : ℝ) * (q.2 : ℝ) * ((p.1 : ℝ) * (q.1 : ℝ)) := by ring
                _ = (p.2 : ℝ) * (q.2 : ℝ) * (((min p.1 q.1 : ℕ) : ℝ) * ((max p.1 q.1 : ℕ) : ℝ)) := by
                    rw [hprod]
                _ = _ := by ring
            simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_sub hle_mm, Nat.cast_ofNat]
            rw [hkey]
            field_simp [hP_pos.ne', hmax_pos.ne']
            ring
          rw [hterm]
          simp only [List.map_cons, List.sum_cons, Nat.cast_add]
          field_simp [hP_pos.ne']
      rw [hrow]
      simp only [List.map_cons, List.sum_cons, Nat.cast_add]
      field_simp [hP_pos.ne']
  have hsq : (fun t => tentKernel P tents t ^ 2) = fun t => tentKernel P tents t * tentKernel P tents t := by
    ext t; ring
  rw [hsq, hbilin tents tents (fun p hp => ⟨hm_pos p hp, hm_le p hp⟩)
    (fun p hp => ⟨hm_pos p hp, hm_le p hp⟩)]
  rfl

/-- Helper 1: Convolution and `L²` Plancherel identities for a normalized measurable density `fn`
supported on `[-1/4, 1/4]` with `∫ fn = 1` and `g(t) ≤ M` on `[-1/2, 1/2]`. -/
lemma autoconv_autocorr_facts {P : ℕ} (hP : 0 < P) (tents : List (ℕ × ℕ))
    (hm_pos : ∀ p ∈ tents, 0 < p.1)
    {fn : ℝ → ℝ} (hfn_meas : Measurable fn) (hfn_nonneg : ∀ x, 0 ≤ fn x)
    (hfn_supp : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → fn x = 0)
    (hfn_int : Integrable fn volume) (hfn_mass : ∫ x, fn x = 1)
    (hfn_memLp : MemLp fn 2 volume) {M : ℝ}
    (hg_le_M : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), (∫ x : ℝ, fn (t - x) * fn x) ≤ M) :
    let K := tentKernel P tents
    let g := fun t : ℝ => ∫ x : ℝ, fn (t - x) * fn x
    let h := fun t : ℝ => ∫ x : ℝ, fn x * fn (x - t)
    Integrable g volume ∧ Integrable h volume ∧ Integrable (fun t => h t ^ 2) volume ∧
    Integrable (fun t => K t * g t) volume ∧ Integrable (fun t => K t * h t) volume ∧
    (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), h t = 1) ∧
    (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), h t ^ 2 ≤ M) := by
  intro K g h
  have hfn_sq_int : Integrable (fun x => fn x ^ 2) volume := hfn_memLp.integrable_sq
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t =>
    integral_nonneg fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _)
  have hh_nonneg : ∀ t, 0 ≤ h t := fun t =>
    integral_nonneg fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _)
  have hg_supp : ∀ t, t ∉ Icc (-1 / 2 : ℝ) (1 / 2) → g t = 0 := by
    intro t ht
    have hz : ∀ x, fn (t - x) * fn x = 0 := by
      intro x
      by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
      · have htx : t - x ∉ Icc (-1 / 4 : ℝ) (1 / 4) := fun hmem => ht
          ⟨by linarith [hx.1, hmem.1], by linarith [hx.2, hmem.2]⟩
        simp [hfn_supp _ htx]
      · simp [hfn_supp _ hx]
    simp [g, hz]
  have hh_supp : ∀ t, t ∉ Icc (-1 / 2 : ℝ) (1 / 2) → h t = 0 := by
    intro t ht
    have hz : ∀ x, fn x * fn (x - t) = 0 := by
      intro x
      by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
      · have hxt : x - t ∉ Icc (-1 / 4 : ℝ) (1 / 4) := fun hmem => ht
          ⟨by linarith [hx.1, hmem.2], by linarith [hx.2, hmem.1]⟩
        simp [hfn_supp _ hxt]
      · simp [hfn_supp _ hx]
    simp [h, hz]
  have hg_meas : AEStronglyMeasurable g volume :=
    (((hfn_meas.comp (measurable_fst.sub measurable_snd)).mul
      (hfn_meas.comp measurable_snd)).aestronglyMeasurable).integral_prod_right'
  have hh_meas : AEStronglyMeasurable h volume :=
    (((hfn_meas.comp measurable_snd).mul
      (hfn_meas.comp (measurable_snd.sub measurable_fst))).aestronglyMeasurable).integral_prod_right'
  have hsub_right_mp : ∀ t : ℝ, MeasurePreserving (fun x : ℝ => x - t) volume volume := fun t => by
    have : (fun x : ℝ => x - t) = fun x => x + (-t) := by ext x; ring
    rw [this]; exact measurePreserving_add_right volume (-t)
  have hg_le_B : ∀ t, g t ≤ ∫ x, fn x ^ 2 := by
    intro t
    have hshift : Integrable (fun x => fn (t - x) ^ 2) volume := hfn_sq_int.comp_sub_left t
    have hprod_int : Integrable (fun x => fn (t - x) * fn x) volume :=
      (hfn_memLp.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hfn_memLp
    calc g t ≤ ∫ x, (fn (t - x) ^ 2 + fn x ^ 2) / 2 :=
          integral_mono hprod_int ((hshift.add hfn_sq_int).div_const 2)
            fun x => by nlinarith [sq_nonneg (fn (t - x) - fn x)]
      _ = ((∫ x, fn (t - x) ^ 2) + ∫ x, fn x ^ 2) / 2 := by
          rw [integral_div, integral_add hshift hfn_sq_int]
      _ = ∫ x, fn x ^ 2 := by
          rw [integral_sub_left_eq_self (fun x => fn x ^ 2) volume t]; ring
  have hh_le_B : ∀ t, h t ≤ ∫ x, fn x ^ 2 := by
    intro t
    have hshift : Integrable (fun x => fn (x - t) ^ 2) volume := hfn_sq_int.comp_sub_right t
    have hprod_int : Integrable (fun x => fn x * fn (x - t)) volume :=
      hfn_memLp.integrable_mul (hfn_memLp.comp_measurePreserving (hsub_right_mp t))
    calc h t ≤ ∫ x, (fn x ^ 2 + fn (x - t) ^ 2) / 2 :=
          integral_mono hprod_int ((hfn_sq_int.add hshift).div_const 2)
            fun x => by nlinarith [sq_nonneg (fn x - fn (x - t))]
      _ = ((∫ x, fn x ^ 2) + ∫ x, fn (x - t) ^ 2) / 2 := by
          rw [integral_div, integral_add hfn_sq_int hshift]
      _ = ∫ x, fn x ^ 2 := by
          rw [integral_sub_right_eq_self (fun x => fn x ^ 2) t]; ring
  set B := ∫ x, fn x ^ 2
  have hg_int : Integrable g volume :=
    integrable_of_bounded_support (-1 / 2) (1 / 2) B hg_meas
      (fun t => by rw [abs_of_nonneg (hg_nonneg t)]; exact hg_le_B t) hg_supp
  have hh_int : Integrable h volume :=
    integrable_of_bounded_support (-1 / 2) (1 / 2) B hh_meas
      (fun t => by rw [abs_of_nonneg (hh_nonneg t)]; exact hh_le_B t) hh_supp
  have hg2_int : Integrable (fun t => g t ^ 2) volume :=
    integrable_of_bounded_support (-1 / 2) (1 / 2) (B ^ 2) (hg_meas.pow 2)
      (fun t => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hg_nonneg t, hg_le_B t])
      (fun t ht => by simp [hg_supp t ht])
  have hh2_int : Integrable (fun t => h t ^ 2) volume :=
    integrable_of_bounded_support (-1 / 2) (1 / 2) (B ^ 2) (hh_meas.pow 2)
      (fun t => by rw [abs_of_nonneg (sq_nonneg _)]; nlinarith [hh_nonneg t, hh_le_B t])
      (fun t ht => by simp [hh_supp t ht])
  let Fn (x : ℝ) : ENNReal := ENNReal.ofReal (fn x)
  have hFn_meas : Measurable Fn := hfn_meas.ennreal_ofReal
  have hFn_mass : ∫⁻ x, Fn x = 1 := by
    rw [← ofReal_integral_eq_lintegral_ofReal hfn_int (ae_of_all _ hfn_nonneg), hfn_mass,
      ENNReal.ofReal_one]
  have hg_ofReal : ∀ t, ENNReal.ofReal (g t) = ∫⁻ x, Fn (t - x) * Fn x := by
    intro t
    have hprod_int : Integrable (fun x => fn (t - x) * fn x) volume :=
      (hfn_memLp.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hfn_memLp
    simp only [g]
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _))]
    congr 1; ext x; exact ENNReal.ofReal_mul (hfn_nonneg _)
  have hh_ofReal : ∀ t, ENNReal.ofReal (h t) = ∫⁻ x, Fn x * Fn (x - t) := by
    intro t
    have hprod_int : Integrable (fun x => fn x * fn (x - t)) volume :=
      hfn_memLp.integrable_mul (hfn_memLp.comp_measurePreserving (hsub_right_mp t))
    simp only [h]
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _))]
    congr 1; ext x; exact ENNReal.ofReal_mul (hfn_nonneg _)
  have hg_mass_all : ∫ t, g t = 1 := by
    have h1 : ENNReal.ofReal (∫ t, g t) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nonneg), ENNReal.ofReal_one]
      simp_rw [hg_ofReal]
      have hm : Measurable (fun p : ℝ × ℝ => Fn (p.1 - p.2) * Fn p.2) :=
        (hFn_meas.comp (measurable_fst.sub measurable_snd)).mul (hFn_meas.comp measurable_snd)
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hinner : ∀ x, ∫⁻ t, Fn (t - x) * Fn x = Fn x := by
        intro x
        have hm1 : Measurable (fun t => Fn (t - x)) := hFn_meas.comp (measurable_id.sub measurable_const)
        rw [lintegral_mul_const _ hm1, lintegral_sub_right_eq_self Fn x, hFn_mass, one_mul]
      simp_rw [hinner, hFn_mass]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hg_nonneg) zero_le_one).mp h1
  have hh_mass_all : ∫ t, h t = 1 := by
    have h1 : ENNReal.ofReal (∫ t, h t) = ENNReal.ofReal 1 := by
      rw [ofReal_integral_eq_lintegral_ofReal hh_int (ae_of_all _ hh_nonneg), ENNReal.ofReal_one]
      simp_rw [hh_ofReal]
      have hm : Measurable (fun p : ℝ × ℝ => Fn p.2 * Fn (p.2 - p.1)) :=
        (hFn_meas.comp measurable_snd).mul (hFn_meas.comp (measurable_snd.sub measurable_fst))
      rw [lintegral_lintegral_swap hm.aemeasurable]
      have hinner : ∀ x, ∫⁻ t, Fn x * Fn (x - t) = Fn x := by
        intro x
        have hm1 : Measurable (fun t => Fn (x - t)) := hFn_meas.comp (measurable_const.sub measurable_id)
        rw [lintegral_const_mul _ hm1, lintegral_sub_left_eq_self Fn x, hFn_mass, mul_one]
      simp_rw [hinner, hFn_mass]
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hh_nonneg) zero_le_one).mp h1
  have hg_mass : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), g t = 1 := by
    rw [← integral_indicator measurableSet_Icc]
    have : (Icc (-1 / 2 : ℝ) (1 / 2)).indicator g = g := by
      ext t; by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hg_supp t ht]
    rw [this, hg_mass_all]
  have hh_mass : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), h t = 1 := by
    rw [← integral_indicator measurableSet_Icc]
    have : (Icc (-1 / 2 : ℝ) (1 / 2)).indicator h = h := by
      ext t; by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hh_supp t ht]
    rw [this, hh_mass_all]
  have hh2_eq_g2 : ∫ t, h t ^ 2 = ∫ t, g t ^ 2 := by
    have h1 : ENNReal.ofReal (∫ t, h t ^ 2) = ENNReal.ofReal (∫ t, g t ^ 2) := by
      rw [ofReal_integral_eq_lintegral_ofReal hh2_int (ae_of_all _ fun t => sq_nonneg _),
        ofReal_integral_eq_lintegral_ofReal hg2_int (ae_of_all _ fun t => sq_nonneg _)]
      have hL : ∀ t, ENNReal.ofReal (h t ^ 2) =
          (∫⁻ x, Fn x * Fn (x - t)) * (∫⁻ u, Fn u * Fn (u - t)) := fun t => by
        rw [sq, ENNReal.ofReal_mul (hh_nonneg t), hh_ofReal t]
      have hR : ∀ t, ENNReal.ofReal (g t ^ 2) =
          (∫⁻ x, Fn (t - x) * Fn x) * (∫⁻ u, Fn (t - u) * Fn u) := fun t => by
        rw [sq, ENNReal.ofReal_mul (hg_nonneg t), hg_ofReal t]
      simp_rw [hL, hR]
      exact lintegral_sq_autocorr_eq_autoconv hFn_meas
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg fun _ => sq_nonneg _)
      (integral_nonneg fun _ => sq_nonneg _)).mp h1
  have hh2_le_M : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), h t ^ 2 ≤ M := by
    have hh2_set : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), h t ^ 2 = ∫ t, h t ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hh_supp t ht]; simp
    have hg2_set : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), g t ^ 2 = ∫ t, g t ^ 2 := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hg_supp t ht]; simp
    rw [hh2_set, hh2_eq_g2, ← hg2_set]
    calc ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), g t ^ 2
        ≤ ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), M * g t := by
          refine setIntegral_mono_on hg2_int.integrableOn (hg_int.integrableOn.const_mul M)
            measurableSet_Icc fun t ht => ?_
          rw [sq]
          exact mul_le_mul_of_nonneg_right (hg_le_M t ht) (hg_nonneg t)
      _ = M * ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), g t := integral_const_mul M g
      _ = M := by rw [hg_mass, mul_one]
  have hK_meas : Measurable K := (continuous_tentKernel P tents).measurable
  have hK_nonneg : ∀ t, 0 ≤ K t := tentKernel_nonneg P tents
  have hK_even : ∀ t, K (-t) = K t := tentKernel_even P tents
  set Kmax : ℝ := (((tents.map fun p => p.2 * p.1).sum : ℕ) : ℝ)
  have hK_le : ∀ t, K t ≤ Kmax := tentKernel_le_sum P hP tents hm_pos
  have hKg_int : Integrable (fun t => K t * g t) volume :=
    integrable_of_bounded_support (-1 / 2) (1 / 2) (Kmax * B)
      (hK_meas.aestronglyMeasurable.mul hg_meas)
      (fun t => by
        rw [abs_of_nonneg (mul_nonneg (hK_nonneg t) (hg_nonneg t))]
        exact mul_le_mul (hK_le t) (hg_le_B t) (hg_nonneg t) (le_trans (hK_nonneg 0) (hK_le 0)))
      (fun t ht => by simp [hg_supp t ht])
  have hKh_int : Integrable (fun t => K t * h t) volume :=
    integrable_of_bounded_support (-1 / 2) (1 / 2) (Kmax * B)
      (hK_meas.aestronglyMeasurable.mul hh_meas)
      (fun t => by
        rw [abs_of_nonneg (mul_nonneg (hK_nonneg t) (hh_nonneg t))]
        exact mul_le_mul (hK_le t) (hh_le_B t) (hh_nonneg t) (le_trans (hK_nonneg 0) (hK_le 0)))
      (fun t ht => by simp [hh_supp t ht])
  exact ⟨hg_int, hh_int, hh2_int, hKg_int, hKh_int, hh_mass, hh2_le_M⟩

/-- Abstract `ENNReal` symmetrization identity: for any measurable even `Kn` and measurable `Fn`,
`∫⁻ x, ∫⁻ y, Kn (x - y) * ((Fn x + Fn (-x)) * (Fn y + Fn (-y))) =
  2 * ∫⁻ x, ∫⁻ y, Kn (x - y) * (Fn x * Fn y) + 2 * ∫⁻ x, ∫⁻ y, Kn (x + y) * (Fn x * Fn y)`. -/
lemma lintegral_even_symm_eq {Kn Fn : ℝ → ENNReal}
    (hKn_meas : Measurable Kn) (hKn_even : ∀ t, Kn (-t) = Kn t)
    (hFn_meas : Measurable Fn) :
    ∫⁻ x : ℝ, ∫⁻ y : ℝ, Kn (x - y) * ((Fn x + Fn (-x)) * (Fn y + Fn (-y))) =
      2 * (∫⁻ x : ℝ, ∫⁻ y : ℝ, Kn (x - y) * (Fn x * Fn y)) +
      2 * (∫⁻ x : ℝ, ∫⁻ y : ℝ, Kn (x + y) * (Fn x * Fn y)) := by
  have hexp4 : ∀ x y : ℝ, Kn (x - y) * ((Fn x + Fn (-x)) * (Fn y + Fn (-y))) =
      (Kn (x - y) * (Fn x * Fn y) + Kn (x - y) * (Fn (-x) * Fn (-y))) +
      (Kn (x - y) * (Fn x * Fn (-y)) + Kn (x - y) * (Fn (-x) * Fn y)) := fun x y => by ring
  simp_rw [hexp4]
  have hm1 : Measurable (fun p : ℝ × ℝ => Kn (p.1 - p.2) * (Fn p.1 * Fn p.2)) :=
    (hKn_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((hFn_meas.comp measurable_fst).mul (hFn_meas.comp measurable_snd))
  have hm2 : Measurable (fun p : ℝ × ℝ => Kn (p.1 - p.2) * (Fn (-p.1) * Fn (-p.2))) :=
    (hKn_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((hFn_meas.comp measurable_fst.neg).mul (hFn_meas.comp measurable_snd.neg))
  have hm3 : Measurable (fun p : ℝ × ℝ => Kn (p.1 - p.2) * (Fn p.1 * Fn (-p.2))) :=
    (hKn_meas.comp (measurable_fst.sub measurable_snd)).mul
      ((hFn_meas.comp measurable_fst).mul (hFn_meas.comp measurable_snd.neg))
  have hsplit_y : ∀ x : ℝ, ∫⁻ y : ℝ,
      ((Kn (x - y) * (Fn x * Fn y) + Kn (x - y) * (Fn (-x) * Fn (-y))) +
       (Kn (x - y) * (Fn x * Fn (-y)) + Kn (x - y) * (Fn (-x) * Fn y))) =
      ((∫⁻ y, Kn (x - y) * (Fn x * Fn y)) + ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn (-y))) +
      ((∫⁻ y, Kn (x - y) * (Fn x * Fn (-y))) + ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn y)) := by
    intro x
    have m1 : Measurable (fun y => Kn (x - y) * (Fn x * Fn y)) :=
      (hKn_meas.comp (measurable_const.sub measurable_id)).mul (measurable_const.mul hFn_meas)
    have m2 : Measurable (fun y => Kn (x - y) * (Fn (-x) * Fn (-y))) :=
      (hKn_meas.comp (measurable_const.sub measurable_id)).mul
        (measurable_const.mul (hFn_meas.comp measurable_neg))
    have m3 : Measurable (fun y => Kn (x - y) * (Fn x * Fn (-y))) :=
      (hKn_meas.comp (measurable_const.sub measurable_id)).mul
        (measurable_const.mul (hFn_meas.comp measurable_neg))
    have m12 : Measurable (fun y => Kn (x - y) * (Fn x * Fn y) + Kn (x - y) * (Fn (-x) * Fn (-y))) :=
      m1.add m2
    rw [lintegral_add_left m12, lintegral_add_left m1, lintegral_add_left m3]
  simp_rw [hsplit_y]
  have ho1 : Measurable (fun x => ∫⁻ y, Kn (x - y) * (Fn x * Fn y)) := hm1.lintegral_prod_right'
  have ho2 : Measurable (fun x => ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn (-y))) := hm2.lintegral_prod_right'
  have ho3 : Measurable (fun x => ∫⁻ y, Kn (x - y) * (Fn x * Fn (-y))) := hm3.lintegral_prod_right'
  have ho12 : Measurable (fun x => (∫⁻ y, Kn (x - y) * (Fn x * Fn y)) +
      ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn (-y))) := ho1.add ho2
  rw [lintegral_add_left ho12, lintegral_add_left ho1, lintegral_add_left ho3]
  have hterm2 : ∫⁻ x, ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn (-y)) =
      ∫⁻ x, ∫⁻ y, Kn (x - y) * (Fn x * Fn y) := by
    have hx := lintegral_neg_eq_self (μ := volume)
      (fun x => ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn (-y)))
    rw [← hx]; congr 1; ext x
    have hy := lintegral_neg_eq_self (μ := volume)
      (fun y => Kn (-x - y) * (Fn (- -x) * Fn (-y)))
    rw [← hy]; congr 1; ext y
    simp only [neg_neg]
    have : -x - -y = -(x - y) := by ring
    rw [this, hKn_even]
  have hterm3 : ∫⁻ x, ∫⁻ y, Kn (x - y) * (Fn x * Fn (-y)) =
      ∫⁻ x, ∫⁻ y, Kn (x + y) * (Fn x * Fn y) := by
    congr 1; ext x
    have hy := lintegral_neg_eq_self (μ := volume) (fun y => Kn (x - y) * (Fn x * Fn (-y)))
    rw [← hy]; congr 1; ext y; simp only [sub_neg_eq_add, neg_neg]
  have hterm4 : ∫⁻ x, ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn y) =
      ∫⁻ x, ∫⁻ y, Kn (x + y) * (Fn x * Fn y) := by
    have hx := lintegral_neg_eq_self (μ := volume)
      (fun x => ∫⁻ y, Kn (x - y) * (Fn (-x) * Fn y))
    rw [← hx]; congr 1; ext x; congr 1; ext y
    simp only [neg_neg]
    have : -x - y = -(x + y) := by ring
    rw [this, hKn_even]
  rw [hterm2, hterm3, hterm4, ← two_mul, ← two_mul]

/-- Helper 1b: Even-symmetrization kernel identity:
`∫∫ K(x - y) fe(x) fe(y) = (1/2) ∫ K g + (1/2) ∫ K h`. -/
lemma tentKernel_even_symmetrization_eq {P : ℕ} (hP : 0 < P) (tents : List (ℕ × ℕ))
    (hm_pos : ∀ p ∈ tents, 0 < p.1)
    {fn : ℝ → ℝ} (hfn_meas : Measurable fn) (hfn_nonneg : ∀ x, 0 ≤ fn x)
    (hfn_supp : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → fn x = 0)
    (hfn_int : Integrable fn volume) (hfn_mass : ∫ x, fn x = 1)
    (hfn_memLp : MemLp fn 2 volume)
    (hKg_int : Integrable (fun t => tentKernel P tents t * (∫ x : ℝ, fn (t - x) * fn x)) volume)
    (hKh_int : Integrable (fun t => tentKernel P tents t * (∫ x : ℝ, fn x * fn (x - t))) volume) :
    let K := tentKernel P tents
    let g := fun t : ℝ => ∫ x : ℝ, fn (t - x) * fn x
    let h := fun t : ℝ => ∫ x : ℝ, fn x * fn (x - t)
    let fe := fun x : ℝ => (fn x + fn (-x)) / 2
    ∫ x, ∫ y, K (x - y) * (fe x * fe y) =
      (1 / 2 : ℝ) * (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * g t) +
      (1 / 2 : ℝ) * (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * h t) := by
  intro K g h fe
  have hK_meas : Measurable K := (continuous_tentKernel P tents).measurable
  have hK_nonneg : ∀ t, 0 ≤ K t := tentKernel_nonneg P tents
  have hK_even : ∀ t, K (-t) = K t := tentKernel_even P tents
  set Kmax : ℝ := (((tents.map fun p => p.2 * p.1).sum : ℕ) : ℝ)
  have hK_le : ∀ t, K t ≤ Kmax := tentKernel_le_sum P hP tents hm_pos
  have hg_nonneg : ∀ t, 0 ≤ g t := fun t => integral_nonneg fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _)
  have hh_nonneg : ∀ t, 0 ≤ h t := fun t => integral_nonneg fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _)
  have hg_supp : ∀ t, t ∉ Icc (-1 / 2 : ℝ) (1 / 2) → g t = 0 := by
    intro t ht
    have hzero : ∀ x, fn (t - x) * fn x = 0 := by
      intro x
      by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
      · have htx : t - x ∉ Icc (-1 / 4 : ℝ) (1 / 4) := by
          intro hm; apply ht; exact ⟨by linarith [hx.1, hm.1], by linarith [hx.2, hm.2]⟩
        simp [hfn_supp (t - x) htx]
      · simp [hfn_supp x hx]
    simp [g, hzero]
  have hh_supp : ∀ t, t ∉ Icc (-1 / 2 : ℝ) (1 / 2) → h t = 0 := by
    intro t ht
    have hzero : ∀ x, fn x * fn (x - t) = 0 := by
      intro x
      by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
      · have hxt : x - t ∉ Icc (-1 / 4 : ℝ) (1 / 4) := by
          intro hm; apply ht; exact ⟨by linarith [hx.1, hm.2], by linarith [hx.2, hm.1]⟩
        simp [hfn_supp (x - t) hxt]
      · simp [hfn_supp x hx]
    simp [h, hzero]
  have hsub_right_mp : ∀ t : ℝ, MeasurePreserving (fun x : ℝ => x - t) volume volume := by
    intro t
    have : (fun x : ℝ => x - t) = (fun x : ℝ => x + (-t)) := by ext x; ring
    rw [this]; exact measurePreserving_add_right volume (-t)
  let Fn (x : ℝ) : ENNReal := ENNReal.ofReal (fn x)
  have hFn_meas : Measurable Fn := hfn_meas.ennreal_ofReal
  have hg_ofReal : ∀ t, ENNReal.ofReal (g t) = ∫⁻ x, Fn (t - x) * Fn x := by
    intro t
    have hprod_int : Integrable (fun x => fn (t - x) * fn x) volume :=
      (hfn_memLp.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hfn_memLp
    simp only [g]
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _))]
    congr 1; ext x; exact ENNReal.ofReal_mul (hfn_nonneg _)
  have hh_ofReal : ∀ t, ENNReal.ofReal (h t) = ∫⁻ x, Fn x * Fn (x - t) := by
    intro t
    have hprod_int : Integrable (fun x => fn x * fn (x - t)) volume :=
      hfn_memLp.integrable_mul (hfn_memLp.comp_measurePreserving (hsub_right_mp t))
    simp only [h]
    rw [ofReal_integral_eq_lintegral_ofReal hprod_int
      (ae_of_all _ fun x => mul_nonneg (hfn_nonneg _) (hfn_nonneg _))]
    congr 1; ext x; exact ENNReal.ofReal_mul (hfn_nonneg _)
  have hfe_meas : Measurable fe := (hfn_meas.add (hfn_meas.comp measurable_neg)).div_const 2
  have hfe_nonneg : ∀ x, 0 ≤ fe x := fun x => by
    have := hfn_nonneg x; have := hfn_nonneg (-x); dsimp [fe]; linarith
  have hfe_int : Integrable fe volume := (hfn_int.add hfn_int.comp_neg).div_const 2
  have hfe_mass : ∫ x, fe x = 1 := by
    have hneg : ∫ x, fn (-x) = ∫ x, fn x := integral_neg_eq_self fn volume
    simp only [fe, integral_div, integral_add hfn_int hfn_int.comp_neg, hneg, hfn_mass]
    ring
  have hconv_id : ∫ x, ∫ y, K (x - y) * (fe x * fe y) =
      (1 / 2 : ℝ) * (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * g t) +
      (1 / 2 : ℝ) * (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * h t) := by
    have hKg_set : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * g t = ∫ t, K t * g t := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hg_supp t ht, mul_zero]
    have hKh_set : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * h t = ∫ t, K t * h t := by
      rw [← integral_indicator measurableSet_Icc]
      congr 1; ext t; by_cases ht : t ∈ Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [indicator_of_mem ht]
      · rw [indicator_of_notMem ht, hh_supp t ht, mul_zero]
    rw [hKg_set, hKh_set]
    let Kn (t : ℝ) : ENNReal := ENNReal.ofReal (K t)
    have hKn_meas : Measurable Kn := hK_meas.ennreal_ofReal
    have hKn_even : ∀ t, Kn (-t) = Kn t := fun t => by simp [Kn, hK_even]
    have hKh_en : ∫⁻ t, Kn t * ∫⁻ x, Fn x * Fn (x - t) = ∫⁻ x, ∫⁻ y, Kn (x - y) * (Fn x * Fn y) := by
      have h1 : ∀ t, Kn t * ∫⁻ x, Fn x * Fn (x - t) = ∫⁻ x, Kn t * (Fn x * Fn (x - t)) := fun t => by
        have hm1 : Measurable (fun x => Fn x * Fn (x - t)) :=
          hFn_meas.mul (hFn_meas.comp (measurable_id.sub measurable_const))
        exact (lintegral_const_mul _ hm1).symm
      simp_rw [h1]
      have hm : Measurable (fun p : ℝ × ℝ => Kn p.1 * (Fn p.2 * Fn (p.2 - p.1))) :=
        (hKn_meas.comp measurable_fst).mul
          ((hFn_meas.comp measurable_snd).mul (hFn_meas.comp (measurable_snd.sub measurable_fst)))
      rw [lintegral_lintegral_swap hm.aemeasurable]
      congr 1; ext x
      have hsub := lintegral_sub_left_eq_self (μ := volume) (fun y => Kn (x - y) * (Fn x * Fn y)) x
      rw [← hsub]; congr 1; ext t
      have : x - (x - t) = t := by ring
      rw [this]
    have hKg_en : ∫⁻ t, Kn t * ∫⁻ x, Fn (t - x) * Fn x = ∫⁻ x, ∫⁻ y, Kn (x + y) * (Fn x * Fn y) := by
      have h1 : ∀ t, Kn t * ∫⁻ x, Fn (t - x) * Fn x = ∫⁻ x, Kn t * (Fn (t - x) * Fn x) := fun t => by
        have hm1 : Measurable (fun x => Fn (t - x) * Fn x) :=
          (hFn_meas.comp (measurable_const.sub measurable_id)).mul hFn_meas
        exact (lintegral_const_mul _ hm1).symm
      simp_rw [h1]
      have hm : Measurable (fun p : ℝ × ℝ => Kn p.1 * (Fn (p.1 - p.2) * Fn p.2)) :=
        (hKn_meas.comp measurable_fst).mul
          ((hFn_meas.comp (measurable_fst.sub measurable_snd)).mul (hFn_meas.comp measurable_snd))
      rw [lintegral_lintegral_swap hm.aemeasurable]
      congr 1; ext x
      have hsub := lintegral_add_right_eq_self (μ := volume) (fun t => Kn t * (Fn (t - x) * Fn x)) x
      rw [← hsub]; congr 1; ext y
      have h1' : y + x - x = y := by ring
      have h2' : y + x = x + y := by ring
      rw [h1', h2']; ring
    let Fe (x : ℝ) : ENNReal := ENNReal.ofReal (fe x)
    have hFe_meas : Measurable Fe := hfe_meas.ennreal_ofReal
    have hFe_eq : ∀ x, ENNReal.ofReal 2 * Fe x = Fn x + Fn (-x) := by
      intro x; simp only [Fe, Fn, fe]
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2),
        ← ENNReal.ofReal_add (hfn_nonneg x) (hfn_nonneg (-x))]
      congr 1; ring
    have hLHS_inner_int : ∀ x, Integrable (fun y => K (x - y) * (fe x * fe y)) volume := by
      intro x
      refine (hfe_int.const_mul (Kmax * fe x)).mono' ?_ ?_
      · exact ((hK_meas.comp (measurable_const.sub measurable_id)).mul
          (measurable_const.mul hfe_meas)).aestronglyMeasurable
      · filter_upwards with y
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hK_nonneg _) (mul_nonneg (hfe_nonneg x) (hfe_nonneg y)))]
        rw [mul_assoc Kmax (fe x) (fe y)]
        exact mul_le_mul_of_nonneg_right (hK_le (x - y))
          (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
    have hLHS_outer_int : Integrable (fun x => ∫ y, K (x - y) * (fe x * fe y)) volume := by
      refine (hfe_int.const_mul Kmax).mono' ?_ ?_
      · exact (((hK_meas.comp (measurable_fst.sub measurable_snd)).mul
          ((hfe_meas.comp measurable_fst).mul (hfe_meas.comp measurable_snd))).aestronglyMeasurable).integral_prod_right'
      · filter_upwards with x
        have hnn : 0 ≤ ∫ y, K (x - y) * (fe x * fe y) :=
          integral_nonneg fun y => mul_nonneg (hK_nonneg _) (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ∫ y, K (x - y) * (fe x * fe y)
            ≤ ∫ y, (Kmax * fe x) * fe y :=
              integral_mono (hLHS_inner_int x) (hfe_int.const_mul _) fun y => by
                rw [mul_assoc Kmax (fe x) (fe y)]
                exact mul_le_mul_of_nonneg_right (hK_le (x - y))
                  (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
          _ = Kmax * fe x := by rw [integral_const_mul, hfe_mass, mul_one]
    have h4_en : ENNReal.ofReal 4 * ENNReal.ofReal (∫ x, ∫ y, K (x - y) * (fe x * fe y)) =
        ENNReal.ofReal 2 * (ENNReal.ofReal (∫ t, K t * g t) + ENNReal.ofReal (∫ t, K t * h t)) := by
      rw [ofReal_integral_eq_lintegral_ofReal hLHS_outer_int
        (ae_of_all _ fun x => integral_nonneg fun y =>
          mul_nonneg (hK_nonneg _) (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))),
        ofReal_integral_eq_lintegral_ofReal hKg_int
          (ae_of_all _ fun t => mul_nonneg (hK_nonneg t) (hg_nonneg t)),
        ofReal_integral_eq_lintegral_ofReal hKh_int
          (ae_of_all _ fun t => mul_nonneg (hK_nonneg t) (hh_nonneg t))]
      have hinner_en : ∀ x, ENNReal.ofReal (∫ y, K (x - y) * (fe x * fe y)) =
          ∫⁻ y, Kn (x - y) * (Fe x * Fe y) := fun x => by
        rw [ofReal_integral_eq_lintegral_ofReal (hLHS_inner_int x)
          (ae_of_all _ fun y => mul_nonneg (hK_nonneg _) (mul_nonneg (hfe_nonneg x) (hfe_nonneg y)))]
        congr 1; ext y; rw [ENNReal.ofReal_mul (hK_nonneg _), ENNReal.ofReal_mul (hfe_nonneg x)]
      simp_rw [hinner_en]
      have h4_pull : ENNReal.ofReal 4 * ∫⁻ x, ∫⁻ y, Kn (x - y) * (Fe x * Fe y) =
          ∫⁻ x, ∫⁻ y, Kn (x - y) * ((Fn x + Fn (-x)) * (Fn y + Fn (-y))) := by
        have hmxy : Measurable (fun p : ℝ × ℝ => Kn (p.1 - p.2) * (Fe p.1 * Fe p.2)) :=
          (hKn_meas.comp (measurable_fst.sub measurable_snd)).mul
            ((hFe_meas.comp measurable_fst).mul (hFe_meas.comp measurable_snd))
        have hmx_out : Measurable (fun x => ∫⁻ y, Kn (x - y) * (Fe x * Fe y)) :=
          hmxy.lintegral_prod_right'
        rw [← lintegral_const_mul _ hmx_out]
        congr 1; ext x
        have hmy : Measurable (fun y => Kn (x - y) * (Fe x * Fe y)) :=
          (hKn_meas.comp (measurable_const.sub measurable_id)).mul (measurable_const.mul hFe_meas)
        rw [← lintegral_const_mul _ hmy]
        congr 1; ext y
        have h4eq : ENNReal.ofReal 4 = ENNReal.ofReal 2 * ENNReal.ofReal 2 := by
          rw [← ENNReal.ofReal_mul (by norm_num)]; norm_num
        rw [h4eq, ← hFe_eq x, ← hFe_eq y]; ring
      rw [h4_pull, lintegral_even_symm_eq hKn_meas hKn_even hFn_meas, ← hKh_en, ← hKg_en]
      have hKg_eq : ∫⁻ t, ENNReal.ofReal (K t * g t) = ∫⁻ t, Kn t * ∫⁻ x, Fn (t - x) * Fn x := by
        congr 1; ext t; rw [ENNReal.ofReal_mul (hK_nonneg t), hg_ofReal t]
      have hKh_eq : ∫⁻ t, ENNReal.ofReal (K t * h t) = ∫⁻ t, Kn t * ∫⁻ x, Fn x * Fn (x - t) := by
        congr 1; ext t; rw [ENNReal.ofReal_mul (hK_nonneg t), hh_ofReal t]
      rw [hKg_eq, hKh_eq]
      have h2eq : ENNReal.ofReal 2 = (2 : ENNReal) := by norm_num
      rw [h2eq]; ring
    have h4_real : 4 * (∫ x, ∫ y, K (x - y) * (fe x * fe y)) =
        2 * ((∫ t, K t * g t) + ∫ t, K t * h t) := by
      have hnnL : 0 ≤ ∫ x, ∫ y, K (x - y) * (fe x * fe y) :=
        integral_nonneg fun x => integral_nonneg fun y =>
          mul_nonneg (hK_nonneg _) (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
      have hnnKg : 0 ≤ ∫ t, K t * g t := integral_nonneg fun t => mul_nonneg (hK_nonneg t) (hg_nonneg t)
      have hnnKh : 0 ≤ ∫ t, K t * h t := integral_nonneg fun t => mul_nonneg (hK_nonneg t) (hh_nonneg t)
      rw [← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 4),
        ← ENNReal.ofReal_add hnnKg hnnKh,
        ← ENNReal.ofReal_mul (by norm_num : (0 : ℝ) ≤ 2)] at h4_en
      exact (ENNReal.ofReal_eq_ofReal_iff (by linarith) (by linarith)).mp h4_en
    linarith
  exact hconv_id

/-- Helper 2: Piecewise-linear grid potential lower bound on `∫∫ K(x - y) fe(x) fe(y)`. -/
lemma tentKernel_potential_lower_bound {P Dr phiMin eInt : ℕ}
    {tents : List (ℕ × ℕ)} {rList : List ℕ}
    (hP : 0 < P) (hDr : 0 < Dr) (hm_pos : ∀ p ∈ tents, 0 < p.1)
    (hphi : ∀ i < P + 1, phiMin ≤ ∑ j ∈ Finset.range (P + 1), kVal tents (natDist i j) * rList.getD j 0)
    (hE : eInt = ∑ i ∈ Finset.range (P + 1), rList.getD i 0 *
      ∑ j ∈ Finset.range (P + 1), kVal tents (natDist i j) * rList.getD j 0)
    {fe : ℝ → ℝ} (hfe_meas : Measurable fe) (hfe_nonneg : ∀ x, 0 ≤ fe x)
    (hfe_int : Integrable fe volume) (hfe_mass : ∫ x, fe x = 1)
    (hfe_supp : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → fe x = 0) :
    (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) / (Dr : ℝ) ^ 2 ≤
      ∫ x : ℝ, ∫ y : ℝ, tentKernel P tents (x - y) * (fe x * fe y) := by
  let K : ℝ → ℝ := tentKernel P tents
  have hK_meas : Measurable K := (continuous_tentKernel P tents).measurable
  have hK_nonneg : ∀ t, 0 ≤ K t := tentKernel_nonneg P tents
  set Kmax : ℝ := (((tents.map fun p => p.2 * p.1).sum : ℕ) : ℝ)
  have hK_le : ∀ t, K t ≤ Kmax := tentKernel_le_sum P hP tents hm_pos
  let r : ℕ → ℝ := fun j => (rList.getD j 0 : ℝ) / (Dr : ℝ)
  have hDr_pos : (0 : ℝ) < (Dr : ℝ) := Nat.cast_pos.mpr hDr
  have hr_nonneg : ∀ j, 0 ≤ r j := fun j => div_nonneg (Nat.cast_nonneg _) hDr_pos.le
  have hpot_sum : ∀ (L : List (ℕ × ℕ)), (∀ p ∈ L, 0 < p.1) →
      2 * ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, tentKernel P L (x - knot P j) * fe x) -
        ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
          r i * r j * tentKernel P L (knot P i - knot P j) ≤
        ∫ x : ℝ, ∫ y : ℝ, tentKernel P L (x - y) * (fe x * fe y) := by
    intro L
    induction L with
    | nil => intro _; simp [tentKernel]
    | cons p ps ih =>
      intro hL
      have hp_pos : (0 : ℝ) < (p.1 : ℝ) := Nat.cast_pos.mpr (hL p (by simp))
      have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
      have ha_pos : 0 < (p.1 : ℝ) / (2 * (P : ℝ)) := by positivity
      have hsingle := tent_potential_ineq_single (P := P) ha_pos hfe_meas hfe_nonneg hfe_int
        hfe_supp r hr_nonneg
      have hih := ih fun q hq => hL q (by simp [hq])
      set c_p : ℝ := ((p.2 * p.1 : ℕ) : ℝ)
      have hcp_nn : 0 ≤ c_p := Nat.cast_nonneg _
      have hcomb : c_p * (2 * ∑ j ∈ Finset.range (P + 1),
            r j * (∫ x : ℝ, tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - knot P j) * fe x) -
          ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
            r i * r j * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (knot P i - knot P j)) +
          (2 * ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, tentKernel P ps (x - knot P j) * fe x) -
          ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
            r i * r j * tentKernel P ps (knot P i - knot P j)) ≤
          c_p * (∫ x, ∫ y, tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y)) +
            ∫ x, ∫ y, tentKernel P ps (x - y) * (fe x * fe y) :=
        add_le_add (mul_le_mul_of_nonneg_left hsingle hcp_nn) hih
      have hsplit_K : ∀ t, tentKernel P (p :: ps) t =
          c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) t + tentKernel P ps t := fun t => by
        simp [tentKernel, c_p]
      set Bps : ℝ := (((ps.map fun q => q.2 * q.1).sum : ℕ) : ℝ)
      have hBps_nn : 0 ≤ Bps := Nat.cast_nonneg _
      have h1d_int : ∀ (j : ℕ),
          Integrable (fun x => c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - knot P j) * fe x) volume ∧
          Integrable (fun x => tentKernel P ps (x - knot P j) * fe x) volume := by
        intro j; constructor
        · refine (hfe_int.const_mul c_p).mono'
            (((measurable_const.mul ((measurable_tent _).comp
              (measurable_id.sub measurable_const))).mul hfe_meas).aestronglyMeasurable) ?_
          filter_upwards with x
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (mul_nonneg hcp_nn (tent_nonneg _ _)) (hfe_nonneg x))]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hcp_nn (tent_le_one ha_pos)) (hfe_nonneg x)
        · refine (hfe_int.const_mul Bps).mono'
            ((((continuous_tentKernel P ps).measurable.comp
              (measurable_id.sub measurable_const)).mul hfe_meas).aestronglyMeasurable) ?_
          filter_upwards with x
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (tentKernel_nonneg _ _ _) (hfe_nonneg x))]
          exact mul_le_mul_of_nonneg_right
            (tentKernel_le_sum P hP ps (fun q hq => hL q (by simp [hq])) _) (hfe_nonneg x)
      have hLHS1 : ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, tentKernel P (p :: ps) (x - knot P j) * fe x) =
          c_p * ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - knot P j) * fe x) +
          ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, tentKernel P ps (x - knot P j) * fe x) := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        congr 1; ext j
        have heq : (fun x => tentKernel P (p :: ps) (x - knot P j) * fe x) =
            fun x => c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - knot P j) * fe x +
              tentKernel P ps (x - knot P j) * fe x := by
          ext x; rw [hsplit_K]; ring
        rw [heq, integral_add (h1d_int j).1 (h1d_int j).2]
        have hpull : (fun x => c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - knot P j) * fe x) =
            fun x => c_p * (tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - knot P j) * fe x) := by ext x; ring
        rw [hpull, integral_const_mul]; ring
      have hLHS2 : ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
            r i * r j * tentKernel P (p :: ps) (knot P i - knot P j) =
          c_p * (∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
            r i * r j * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (knot P i - knot P j)) +
          ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
            r i * r j * tentKernel P ps (knot P i - knot P j) := by
        simp_rw [hsplit_K, mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; congr 1; ext i; congr 1; ext j; ring
      have h2d_inner : ∀ x,
          Integrable (fun y => c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y)) volume ∧
          Integrable (fun y => tentKernel P ps (x - y) * (fe x * fe y)) volume := by
        intro x; constructor
        · refine (hfe_int.const_mul (c_p * fe x)).mono'
            (((measurable_const.mul ((measurable_tent _).comp
              (measurable_const.sub measurable_id))).mul (measurable_const.mul hfe_meas)).aestronglyMeasurable) ?_
          filter_upwards with y
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (mul_nonneg hcp_nn (tent_nonneg _ _)) (mul_nonneg (hfe_nonneg x) (hfe_nonneg y)))]
          rw [mul_assoc c_p (fe x) (fe y)]
          exact mul_le_mul_of_nonneg_right
            (mul_le_of_le_one_right hcp_nn (tent_le_one ha_pos))
            (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
        · refine (hfe_int.const_mul (Bps * fe x)).mono'
            ((((continuous_tentKernel P ps).measurable.comp
              (measurable_const.sub measurable_id)).mul (measurable_const.mul hfe_meas)).aestronglyMeasurable) ?_
          filter_upwards with y
          rw [Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (tentKernel_nonneg _ _ _) (mul_nonneg (hfe_nonneg x) (hfe_nonneg y)))]
          have hle : tentKernel P ps (x - y) ≤ Bps :=
            tentKernel_le_sum P hP ps (fun q hq => hL q (by simp [hq])) (x - y)
          rw [mul_assoc Bps (fe x) (fe y)]
          exact mul_le_mul_of_nonneg_right hle (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
      have h2d_outer1 : Integrable (fun x => ∫ y, c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y)) volume := by
        refine (hfe_int.const_mul c_p).mono'
          ((((measurable_const.mul ((measurable_tent _).comp (measurable_fst.sub measurable_snd))).mul
            ((hfe_meas.comp measurable_fst).mul (hfe_meas.comp measurable_snd))).aestronglyMeasurable).integral_prod_right') ?_
        filter_upwards with x
        have hnn : 0 ≤ ∫ y, c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y) :=
          integral_nonneg fun y => mul_nonneg (mul_nonneg hcp_nn (tent_nonneg _ _))
            (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ∫ y, c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y)
            ≤ ∫ y, (c_p * fe x) * fe y :=
              integral_mono (h2d_inner x).1 (hfe_int.const_mul _) fun y => by
                rw [mul_assoc c_p (fe x) (fe y)]
                exact mul_le_mul_of_nonneg_right
                  (mul_le_of_le_one_right hcp_nn (tent_le_one ha_pos))
                  (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
          _ = c_p * fe x := by rw [integral_const_mul, hfe_mass, mul_one]
      have h2d_outer2 : Integrable (fun x => ∫ y, tentKernel P ps (x - y) * (fe x * fe y)) volume := by
        refine (hfe_int.const_mul Bps).mono'
          (((((continuous_tentKernel P ps).measurable.comp (measurable_fst.sub measurable_snd)).mul
            ((hfe_meas.comp measurable_fst).mul (hfe_meas.comp measurable_snd))).aestronglyMeasurable).integral_prod_right') ?_
        filter_upwards with x
        have hnn : 0 ≤ ∫ y, tentKernel P ps (x - y) * (fe x * fe y) :=
          integral_nonneg fun y => mul_nonneg (tentKernel_nonneg _ _ _)
            (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
        rw [Real.norm_eq_abs, abs_of_nonneg hnn]
        calc ∫ y, tentKernel P ps (x - y) * (fe x * fe y)
            ≤ ∫ y, (Bps * fe x) * fe y :=
              integral_mono (h2d_inner x).2 (hfe_int.const_mul _) fun y => by
                have hle : tentKernel P ps (x - y) ≤ Bps :=
                  tentKernel_le_sum P hP ps (fun q hq => hL q (by simp [hq])) (x - y)
                rw [mul_assoc Bps (fe x) (fe y)]
                exact mul_le_mul_of_nonneg_right hle (mul_nonneg (hfe_nonneg x) (hfe_nonneg y))
          _ = Bps * fe x := by rw [integral_const_mul, hfe_mass, mul_one]
      have hRHS_eq : ∫ x, ∫ y, tentKernel P (p :: ps) (x - y) * (fe x * fe y) =
          c_p * (∫ x, ∫ y, tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y)) +
          ∫ x, ∫ y, tentKernel P ps (x - y) * (fe x * fe y) := by
        have hstep : (fun x => ∫ y, tentKernel P (p :: ps) (x - y) * (fe x * fe y)) =
            fun x => (∫ y, c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y)) +
              ∫ y, tentKernel P ps (x - y) * (fe x * fe y) := by
          ext x
          have : (fun y => tentKernel P (p :: ps) (x - y) * (fe x * fe y)) =
              fun y => c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y) +
                tentKernel P ps (x - y) * (fe x * fe y) := by ext y; rw [hsplit_K]; ring
          rw [this, integral_add (h2d_inner x).1 (h2d_inner x).2]
        rw [hstep, integral_add h2d_outer1 h2d_outer2]
        congr 1
        have hpull : (fun x => ∫ y, c_p * tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y)) =
            fun x => c_p * ∫ y, tent ((p.1 : ℝ) / (2 * (P : ℝ))) (x - y) * (fe x * fe y) := by
          ext x; rw [← integral_const_mul]; congr 1; ext y; ring
        rw [hpull, integral_const_mul]
      rw [hLHS1, hLHS2, hRHS_eq]
      linarith
  have hpot := hpot_sum tents hm_pos
  let Φ (x : ℝ) : ℝ := ∑ j ∈ Finset.range (P + 1), r j * K (x - knot P j)
  have hPhi_knot : ∀ i < P + 1, (phiMin : ℝ) / (Dr : ℝ) ≤ Φ (knot P i) := by
    intro i hi
    have hsum : Φ (knot P i) =
        ((∑ j ∈ Finset.range (P + 1), kVal tents (natDist i j) * rList.getD j 0 : ℕ) : ℝ) /
          (Dr : ℝ) := by
      simp only [Φ, r, K]
      rw [Nat.cast_sum, Finset.sum_div]
      congr 1; ext j
      rw [tentKernel_at_knots hP tents hm_pos i j, Nat.cast_mul]
      ring
    rw [hsum]
    exact div_le_div_of_nonneg_right (Nat.cast_le.mpr (hphi i hi)) hDr_pos.le
  have hPhi_all : ∀ x ∈ Icc (-1 / 4 : ℝ) (1 / 4), (phiMin : ℝ) / (Dr : ℝ) ≤ Φ x := by
    intro x hx
    have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
    let u : ℝ := (x + 1 / 4) * (2 * (P : ℝ))
    have hu0 : 0 ≤ u := mul_nonneg (by linarith [hx.1]) (by positivity)
    have huP : u ≤ (P : ℝ) := by
      have : x + 1 / 4 ≤ 1 / 2 := by linarith [hx.2]
      dsimp only [u]; nlinarith
    let i : ℕ := min (P - 1) ⌊u⌋₊
    have hi_lt : i < P := lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt hP Nat.one_pos)
    have hi_le_u : (i : ℝ) ≤ u := le_trans (Nat.cast_le.mpr (min_le_right _ _)) (Nat.floor_le hu0)
    have hu_le_i1 : u ≤ (i : ℝ) + 1 := by
      by_cases hfl : ⌊u⌋₊ ≤ P - 1
      · have : i = ⌊u⌋₊ := min_eq_right hfl
        rw [this]; exact (Nat.lt_floor_add_one u).le
      · have : i = P - 1 := min_eq_left (by omega)
        rw [this, Nat.cast_sub hP, Nat.cast_one]; linarith
    let t : ℝ := u - (i : ℝ)
    have ht0 : 0 ≤ t := by linarith
    have ht1 : t ≤ 1 := by linarith
    have hx_repr : x = (1 - t) * knot P i + t * knot P (i + 1) := by
      simp only [t, u, knot, Nat.cast_add, Nat.cast_one]
      field_simp [hP_pos.ne']
      ring
    have hPhi_aff : Φ x = (1 - t) * Φ (knot P i) + t * Φ (knot P (i + 1)) := by
      rw [hx_repr]
      simp only [Φ, K, Finset.mul_sum, ← Finset.sum_add_distrib]
      congr 1; ext j
      rw [tentKernel_affine_on_grid hP tents hm_pos ht0 ht1]
      ring
    rw [hPhi_aff]
    have h1 := hPhi_knot i (by omega)
    have h2 := hPhi_knot (i + 1) (by omega)
    nlinarith
  have hterm_int : ∀ j, Integrable (fun x => r j * (K (x - knot P j) * fe x)) volume := by
    intro j
    have hm : Measurable (fun x => K (x - knot P j) * fe x) :=
      (hK_meas.comp (measurable_id.sub measurable_const)).mul hfe_meas
    refine ((hfe_int.const_mul Kmax).mono' hm.aestronglyMeasurable
      (ae_of_all _ fun x => by
        rw [Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (hK_nonneg _) (hfe_nonneg x))]
        exact mul_le_mul_of_nonneg_right (hK_le _) (hfe_nonneg x))).const_mul (r j)
  have hPhi_int : ∑ j ∈ Finset.range (P + 1), r j * (∫ x : ℝ, K (x - knot P j) * fe x) =
      ∫ x, Φ x * fe x := by
    have hexp : (fun x => Φ x * fe x) =
        fun x => ∑ j ∈ Finset.range (P + 1), r j * (K (x - knot P j) * fe x) := by
      ext x; simp only [Φ, Finset.sum_mul]; congr 1; ext j; ring
    rw [hexp, integral_finsetSum _ fun j _ => hterm_int j]
    congr 1; ext j; rw [integral_const_mul]
  have hPhi_ge : (phiMin : ℝ) / (Dr : ℝ) ≤ ∫ x, Φ x * fe x := by
    have hPhi_fe_int : Integrable (fun x => Φ x * fe x) volume := by
      have hexp : (fun x => Φ x * fe x) =
          fun x => ∑ j ∈ Finset.range (P + 1), r j * (K (x - knot P j) * fe x) := by
        ext x; simp only [Φ, Finset.sum_mul]; congr 1; ext j; ring
      rw [hexp]
      exact integrable_finsetSum _ fun j _ => hterm_int j
    calc (phiMin : ℝ) / (Dr : ℝ) = ((phiMin : ℝ) / (Dr : ℝ)) * ∫ x, fe x := by rw [hfe_mass, mul_one]
      _ = ∫ x, ((phiMin : ℝ) / (Dr : ℝ)) * fe x := (integral_const_mul _ _).symm
      _ ≤ ∫ x, Φ x * fe x := by
          refine integral_mono (hfe_int.const_mul _) hPhi_fe_int fun x => ?_
          by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
          · exact mul_le_mul_of_nonneg_right (hPhi_all x hx) (hfe_nonneg x)
          · simp [hfe_supp x hx]
  have hE_eq : ∑ i ∈ Finset.range (P + 1), ∑ j ∈ Finset.range (P + 1),
      r i * r j * K (knot P i - knot P j) = (eInt : ℝ) / (Dr : ℝ) ^ 2 := by
    rw [hE, Nat.cast_sum, Finset.sum_div]
    congr 1; ext i
    simp only [r, K, Nat.cast_mul, Nat.cast_sum, Finset.mul_sum, Finset.sum_div]
    congr 1; ext j
    rw [tentKernel_at_knots hP tents hm_pos i j]
    field_simp [hDr_pos.ne']
  have hgam_eq : (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) / (Dr : ℝ) ^ 2 =
      2 * ((phiMin : ℝ) / (Dr : ℝ)) - (eInt : ℝ) / (Dr : ℝ) ^ 2 := by
    field_simp [hDr_pos.ne']
  rw [hgam_eq]
  linarith [hpot, hPhi_int, hPhi_ge, hE_eq]

/-- Helper 3: Pure algebraic step deducing `pC / qC ≤ M` from the Cauchy-Schwarz variance bound
and the four natural-number certificate inequalities. -/
lemma cert_algebra_bound {P Dr pC qC phiMin eInt s1 s2 : ℕ}
    (hP : 0 < P) (hDr : 0 < Dr) (hqC : 0 < qC) (hC_ge1 : qC ≤ pC)
    (hG : eInt ≤ 2 * Dr * phiMin)
    (hV : 3 * s1 ^ 2 ≤ 2 * P * s2)
    (hL : (pC + qC) * s1 * Dr ^ 2 ≤ 4 * P * qC * (2 * Dr * phiMin - eInt))
    (hQuad : (2 * P * s2 - 3 * s1 ^ 2) * (pC - qC) * qC * Dr ^ 4 ≤
      3 * (4 * P * qC * (2 * Dr * phiMin - eInt) - (pC + qC) * s1 * Dr ^ 2) ^ 2)
    (hs1_pos : 0 < s1)
    {Kg Kh M : ℝ}
    (hKg_le : Kg ≤ M * ((s1 : ℝ) / (2 * (P : ℝ))))
    (hgam_le : (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) / (Dr : ℝ) ^ 2 ≤
      (1 / 2 : ℝ) * Kg + (1 / 2 : ℝ) * Kh)
    (hCS2 : (Kh - (s1 : ℝ) / (2 * (P : ℝ))) ^ 2 ≤
      ((s2 : ℝ) / (6 * (P : ℝ)) - ((s1 : ℝ) / (2 * (P : ℝ))) ^ 2) * (M - 1))
    (hVK_nn : 0 ≤ (s2 : ℝ) / (6 * (P : ℝ)) - ((s1 : ℝ) / (2 * (P : ℝ))) ^ 2) :
    (pC : ℝ) / (qC : ℝ) ≤ M := by
  set I1 : ℝ := (s1 : ℝ) / (2 * (P : ℝ))
  set I2 : ℝ := (s2 : ℝ) / (6 * (P : ℝ))
  set VK : ℝ := I2 - I1 ^ 2
  set gamma : ℝ := (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) / (Dr : ℝ) ^ 2
  set C : ℝ := (pC : ℝ) / (qC : ℝ)
  have hP_pos : (0 : ℝ) < (P : ℝ) := Nat.cast_pos.mpr hP
  have hDr_pos : (0 : ℝ) < (Dr : ℝ) := Nat.cast_pos.mpr hDr
  have hqC_pos : (0 : ℝ) < (qC : ℝ) := Nat.cast_pos.mpr hqC
  have hI1_pos : 0 < I1 := by
    have : (0 : ℝ) < (s1 : ℝ) := Nat.cast_pos.mpr hs1_pos
    simp only [I1]; positivity
  have hL_eq : 2 * gamma - (C + 1) * I1 =
      (4 * (P : ℝ) * (qC : ℝ) * (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) -
        ((pC : ℝ) + (qC : ℝ)) * (s1 : ℝ) * (Dr : ℝ) ^ 2) /
        (2 * (P : ℝ) * (qC : ℝ) * (Dr : ℝ) ^ 2) := by
    simp only [gamma, C, I1]; field_simp [hP_pos.ne', hqC_pos.ne', hDr_pos.ne']; ring
  have hL_real : 0 ≤ 2 * gamma - (C + 1) * I1 := by
    have hL_r : ((pC : ℝ) + (qC : ℝ)) * (s1 : ℝ) * (Dr : ℝ) ^ 2 ≤
        4 * (P : ℝ) * (qC : ℝ) * (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) := by
      have hcast := Nat.cast_le (α := ℝ).mpr hL
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_sub hG] at hcast
      exact hcast
    rw [hL_eq]; exact div_nonneg (by linarith) (by positivity)
  have hQuad_real : VK * (C - 1) ≤ (2 * gamma - (C + 1) * I1) ^ 2 := by
    have hQ_r : (2 * (P : ℝ) * (s2 : ℝ) - 3 * (s1 : ℝ) ^ 2) * ((pC : ℝ) - (qC : ℝ)) *
        (qC : ℝ) * (Dr : ℝ) ^ 4 ≤
        3 * (4 * (P : ℝ) * (qC : ℝ) * (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) -
          ((pC : ℝ) + (qC : ℝ)) * (s1 : ℝ) * (Dr : ℝ) ^ 2) ^ 2 := by
      have hcast := Nat.cast_le (α := ℝ).mpr hQuad
      simp only [Nat.cast_mul, Nat.cast_add, Nat.cast_pow, Nat.cast_ofNat,
        Nat.cast_sub hV, Nat.cast_sub hC_ge1, Nat.cast_sub hL, Nat.cast_sub hG] at hcast
      exact hcast
    have hVK_eq : VK = (2 * (P : ℝ) * (s2 : ℝ) - 3 * (s1 : ℝ) ^ 2) / (12 * (P : ℝ) ^ 2) := by
      simp only [VK, I1, I2]; field_simp [hP_pos.ne']; ring
    have hC1 : C - 1 = ((pC : ℝ) - (qC : ℝ)) / (qC : ℝ) := by
      simp only [C]; field_simp [hqC_pos.ne']
    rw [hVK_eq, hL_eq, hC1, div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity)]
    calc (2 * (P : ℝ) * (s2 : ℝ) - 3 * (s1 : ℝ) ^ 2) * ((pC : ℝ) - (qC : ℝ)) *
          (2 * (P : ℝ) * (qC : ℝ) * (Dr : ℝ) ^ 2) ^ 2
        = 4 * (P : ℝ) ^ 2 * (qC : ℝ) *
          ((2 * (P : ℝ) * (s2 : ℝ) - 3 * (s1 : ℝ) ^ 2) * ((pC : ℝ) - (qC : ℝ)) *
            (qC : ℝ) * (Dr : ℝ) ^ 4) := by ring
      _ ≤ 4 * (P : ℝ) ^ 2 * (qC : ℝ) *
          (3 * (4 * (P : ℝ) * (qC : ℝ) * (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) -
            ((pC : ℝ) + (qC : ℝ)) * (s1 : ℝ) * (Dr : ℝ) ^ 2) ^ 2) :=
          mul_le_mul_of_nonneg_left hQ_r (by positivity)
      _ = (4 * (P : ℝ) * (qC : ℝ) * (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) -
            ((pC : ℝ) + (qC : ℝ)) * (s1 : ℝ) * (Dr : ℝ) ^ 2) ^ 2 *
          (12 * (P : ℝ) ^ 2 * (qC : ℝ)) := by ring
  by_contra hlt
  push Not at hlt
  have hgap : 2 * gamma - (C + 1) * I1 < Kh - I1 := by
    have h1 : 2 * gamma - (M + 1) * I1 ≤ Kh - I1 := by linarith [hgam_le, hKg_le]
    have h2 : (M + 1) * I1 < (C + 1) * I1 := mul_lt_mul_of_pos_right (by linarith) hI1_pos
    linarith
  have hsq_lt : (2 * gamma - (C + 1) * I1) ^ 2 < (Kh - I1) ^ 2 := by nlinarith
  have hVK_M : VK * (M - 1) ≤ VK * (C - 1) := mul_le_mul_of_nonneg_left (by linarith) hVK_nn
  linarith

/-- Master lower-bound theorem: any verified natural-number positive-tent certificate proves
`pC / qC * (∫ x in (-1/4)..(1/4), f x)² ≤ sSup {∫ x, f (t - x) * f x | t ∈ [-1/2, 1/2]}`
for every nonnegative `f ∈ L²(ℝ)`. -/
theorem autoconvolution_lower_bound_of_cert
    {P Dr pC qC phiMin eInt s1 s2 : ℕ}
    {tents : List (ℕ × ℕ)} {rList : List ℕ}
    (hP : 0 < P) (hDr : 0 < Dr) (hqC : 0 < qC) (hC_ge1 : qC ≤ pC)
    (hm_pos : ∀ p ∈ tents, 0 < p.1) (hm_le : ∀ p ∈ tents, p.1 ≤ P)
    (hs1 : s1 = (tents.map fun p => p.2 * p.1 * p.1).sum)
    (hs2 : s2 = s2Nat tents)
    (hphi : ∀ i < P + 1, phiMin ≤ ∑ j ∈ Finset.range (P + 1), kVal tents (natDist i j) * rList.getD j 0)
    (hE : eInt = ∑ i ∈ Finset.range (P + 1), rList.getD i 0 *
      ∑ j ∈ Finset.range (P + 1), kVal tents (natDist i j) * rList.getD j 0)
    (hG : eInt ≤ 2 * Dr * phiMin)
    (hV : 3 * s1 ^ 2 ≤ 2 * P * s2)
    (hL : (pC + qC) * s1 * Dr ^ 2 ≤ 4 * P * qC * (2 * Dr * phiMin - eInt))
    (hQuad : (2 * P * s2 - 3 * s1 ^ 2) * (pC - qC) * qC * Dr ^ 4 ≤
      3 * (4 * P * qC * (2 * Dr * phiMin - eInt) - (pC + qC) * s1 * Dr ^ 2) ^ 2)
    (hs1_pos : 0 < s1)
    ⦃f : ℝ → ℝ⦄ (hf_nonneg : 0 ≤ f) (hf : MemLp f 2 volume) :
    ((pC : ℝ) / (qC : ℝ)) * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
      sSup {y : ℝ | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∫ x : ℝ, f (t - x) * f x = y} := by
  have hf_sq_int : Integrable (fun x => f x ^ 2) volume := hf.integrable_sq
  have hmul_int : ∀ t : ℝ, Integrable (fun x => f (t - x) * f x) volume := fun t =>
    (hf.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hf
  set S_set := {y : ℝ | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∫ x : ℝ, f (t - x) * f x = y}
  have hbdd : BddAbove S_set := by
    refine ⟨∫ x, f x ^ 2, ?_⟩
    rintro y ⟨t, _, rfl⟩
    have hshift_sq : Integrable (fun x => f (t - x) ^ 2) volume := hf_sq_int.comp_sub_left t
    calc ∫ x, f (t - x) * f x
        ≤ ∫ x, (f (t - x) ^ 2 + f x ^ 2) / 2 :=
          integral_mono (hmul_int t) ((hshift_sq.add hf_sq_int).div_const 2)
            fun x => by nlinarith [sq_nonneg (f (t - x) - f x)]
      _ = ((∫ x, f (t - x) ^ 2) + ∫ x, f x ^ 2) / 2 := by
          rw [integral_div, integral_add hshift_sq hf_sq_int]
      _ = ∫ x, f x ^ 2 := by
          rw [integral_sub_left_eq_self (fun x => f x ^ 2) volume t]; ring
  let f1 := hf.aestronglyMeasurable.mk f
  have hf1_meas : Measurable f1 := hf.aestronglyMeasurable.stronglyMeasurable_mk.measurable
  have hf1_ae : f =ᵐ[volume] f1 := hf.aestronglyMeasurable.ae_eq_mk
  let f0 : ℝ → ℝ := (Icc (-1 / 4 : ℝ) (1 / 4)).indicator (fun x => max 0 (f1 x))
  have hf0_meas : Measurable f0 := (measurable_const.max hf1_meas).indicator measurableSet_Icc
  have hf0_nonneg : ∀ x, 0 ≤ f0 x := fun x => indicator_nonneg (fun _ _ => le_max_left _ _) x
  have hf0_supp : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → f0 x = 0 := fun x hx =>
    indicator_of_notMem hx _
  have hf0_ae_ind : f0 =ᵐ[volume] (Icc (-1 / 4 : ℝ) (1 / 4)).indicator f := by
    filter_upwards [hf1_ae] with x hx
    simp only [f0]
    by_cases hmem : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
    · have hfx : 0 ≤ f x := hf_nonneg x
      rw [indicator_of_mem hmem, indicator_of_mem hmem, ← hx, max_eq_right hfx]
    · rw [indicator_of_notMem hmem, indicator_of_notMem hmem]
  have hf0_ae_le : ∀ᵐ x ∂volume, f0 x ≤ f x := by
    filter_upwards [hf0_ae_ind] with x hx
    rw [hx]
    by_cases hmem : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
    · rw [indicator_of_mem hmem]
    · rw [indicator_of_notMem hmem]; exact hf_nonneg x
  have hf0_memLp : MemLp f0 2 volume := (hf.indicator measurableSet_Icc).ae_eq hf0_ae_ind.symm
  have hf0_int : Integrable f0 volume := by
    have : Fact (volume (Icc (-1 / 4 : ℝ) (1 / 4)) < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
    have h1 : IntegrableOn f (Icc (-1 / 4 : ℝ) (1 / 4)) volume :=
      (hf.restrict (Icc (-1 / 4 : ℝ) (1 / 4))).integrable one_le_two
    exact ((integrable_indicator_iff measurableSet_Icc).mpr h1).congr hf0_ae_ind.symm
  have hI_eq : ∫ x, f0 x = ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x := by
    rw [integral_congr_ae hf0_ae_ind, integral_indicator measurableSet_Icc,
      intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
      setIntegral_congr_set Ioc_ae_eq_Icc]
  set I := ∫ x, f0 x
  have hI_nonneg : 0 ≤ I := integral_nonneg hf0_nonneg
  rw [← hI_eq]
  rcases hI_nonneg.eq_or_lt with hI0 | hI_pos
  · rw [← hI0]; simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    have h0_mem : (∫ x : ℝ, f (0 - x) * f x) ∈ S_set := ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    exact le_trans (integral_nonneg fun x => mul_nonneg (hf_nonneg _) (hf_nonneg _))
      (le_csSup hbdd h0_mem)
  let fn (x : ℝ) : ℝ := I⁻¹ * f0 x
  have hfn_meas : Measurable fn := measurable_const.mul hf0_meas
  have hfn_nonneg : ∀ x, 0 ≤ fn x := fun x => mul_nonneg (inv_nonneg.mpr hI_pos.le) (hf0_nonneg x)
  have hfn_supp : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → fn x = 0 := fun x hx => by
    simp [fn, hf0_supp x hx]
  have hfn_int : Integrable fn volume := hf0_int.const_mul I⁻¹
  have hfn_mass : ∫ x, fn x = 1 := by
    simp only [fn, integral_const_mul]; exact inv_mul_cancel₀ hI_pos.ne'
  have hfn_memLp : MemLp fn 2 volume := hf0_memLp.const_mul I⁻¹
  set M_orig := sSup S_set
  set M := M_orig / I ^ 2
  have hg_le_M : ∀ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), (∫ x : ℝ, fn (t - x) * fn x) ≤ M := by
    intro t ht
    have hf0_mul_int : Integrable (fun x => f0 (t - x) * f0 x) volume :=
      (hf0_memLp.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hf0_memLp
    have hf0_ae_shift : ∀ᵐ x ∂volume, f0 (t - x) ≤ f (t - x) :=
      (Measure.measurePreserving_sub_left volume t).quasiMeasurePreserving.ae hf0_ae_le
    have hmono : ∫ x, f0 (t - x) * f0 x ≤ ∫ x, f (t - x) * f x := by
      refine integral_mono_ae hf0_mul_int (hmul_int t) ?_
      filter_upwards [hf0_ae_shift, hf0_ae_le] with x hx1 hx2
      exact mul_le_mul hx1 hx2 (hf0_nonneg x) (hf_nonneg (t - x))
    have hgt : (∫ x, fn (t - x) * fn x) = (∫ x, f0 (t - x) * f0 x) / I ^ 2 := by
      have : (fun x => fn (t - x) * fn x) = fun x => (f0 (t - x) * f0 x) / I ^ 2 := by
        ext x; simp only [fn]; field_simp [hI_pos.ne']
      rw [this, integral_div]
    rw [hgt]
    exact div_le_div_of_nonneg_right (le_trans hmono (le_csSup hbdd ⟨t, ht, rfl⟩)) (sq_nonneg I)
  have hfacts := autoconv_autocorr_facts hP tents hm_pos hfn_meas hfn_nonneg hfn_supp hfn_int
    hfn_mass hfn_memLp hg_le_M
  dsimp only at hfacts
  rcases hfacts with ⟨hg_int, hh_int, hh2_int, hKg_int, hKh_int, hh_mass, hh2_le_M⟩
  have hconv_id := tentKernel_even_symmetrization_eq hP tents hm_pos hfn_meas hfn_nonneg hfn_supp
    hfn_int hfn_mass hfn_memLp hKg_int hKh_int
  dsimp only at hconv_id
  let K := tentKernel P tents
  let g := fun t : ℝ => ∫ x : ℝ, fn (t - x) * fn x
  let h := fun t : ℝ => ∫ x : ℝ, fn x * fn (x - t)
  let fe := fun x : ℝ => (fn x + fn (-x)) / 2
  have hfe_meas : Measurable fe := (hfn_meas.add (hfn_meas.comp measurable_neg)).div_const 2
  have hfe_nonneg : ∀ x, 0 ≤ fe x := fun x => by
    have := hfn_nonneg x; have := hfn_nonneg (-x); dsimp [fe]; linarith
  have hfe_int : Integrable fe volume := (hfn_int.add hfn_int.comp_neg).div_const 2
  have hfe_supp : ∀ x, x ∉ Icc (-1 / 4 : ℝ) (1 / 4) → fe x = 0 := by
    intro x hx
    have hnx : -x ∉ Icc (-1 / 4 : ℝ) (1 / 4) := fun hm => hx ⟨by linarith [hm.2], by linarith [hm.1]⟩
    simp [fe, hfn_supp x hx, hfn_supp (-x) hnx]
  have hfe_mass : ∫ x, fe x = 1 := by
    have hneg : ∫ x, fn (-x) = ∫ x, fn x := integral_neg_eq_self fn volume
    simp only [fe, integral_div, integral_add hfn_int hfn_int.comp_neg, hneg, hfn_mass]
    ring
  have hpot_lb := tentKernel_potential_lower_bound hP hDr hm_pos hphi hE hfe_meas hfe_nonneg
    hfe_int hfe_mass hfe_supp
  set I1 : ℝ := (s1 : ℝ) / (2 * (P : ℝ))
  set I2 : ℝ := (s2 : ℝ) / (6 * (P : ℝ))
  set VK : ℝ := I2 - I1 ^ 2
  set gamma : ℝ := (2 * (Dr : ℝ) * (phiMin : ℝ) - (eInt : ℝ)) / (Dr : ℝ) ^ 2
  have hK_cont : Continuous K := continuous_tentKernel P tents
  have hK_I1 : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t = I1 := by
    simp only [I1, K, hs1]; exact integral_tentKernel hP tents hm_pos hm_le
  have hK_I2 : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t ^ 2 = I2 := by
    simp only [I2, K, hs2]; exact integral_tentKernel_sq hP tents hm_pos hm_le
  have hKg_le : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * g t ≤ M * I1 := by
    calc ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * g t
        ≤ ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), M * K t := by
          refine setIntegral_mono_on hKg_int.integrableOn
            ((hK_cont.continuousOn.integrableOn_Icc).const_mul M) measurableSet_Icc fun t ht => ?_
          rw [mul_comm M (K t)]
          exact mul_le_mul_of_nonneg_left (hg_le_M t ht) (tentKernel_nonneg P tents t)
      _ = M * I1 := by rw [integral_const_mul, hK_I1]
  have hgam_le : gamma ≤ (1 / 2 : ℝ) * (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * g t) +
      (1 / 2 : ℝ) * (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * h t) := by
    rw [← hconv_id]; exact hpot_lb
  have hvol1 : ∫ _t in Icc (-1 / 2 : ℝ) (1 / 2), (1 : ℝ) = 1 := by
    rw [setIntegral_const, smul_eq_mul, mul_one, Measure.real, Real.volume_Icc]; norm_num
  have hK_ion : IntegrableOn K (Icc (-1 / 2 : ℝ) (1 / 2)) volume := hK_cont.continuousOn.integrableOn_Icc
  have hK2_ion : IntegrableOn (fun t => K t ^ 2) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    (hK_cont.pow 2).continuousOn.integrableOn_Icc
  have hc_ion : ∀ c : ℝ, IntegrableOn (fun _ => c) (Icc (-1 / 2 : ℝ) (1 / 2)) volume := fun c =>
    integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne)
  have hu2_int : IntegrableOn (fun t => (K t - I1) ^ 2) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
    ((hK_cont.sub continuous_const).pow 2).continuousOn.integrableOn_Icc
  have hv2_int : IntegrableOn (fun t => (h t - 1) ^ 2) (Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
    have : (fun t => (h t - 1) ^ 2) = fun t => (h t ^ 2 - 2 * h t) + 1 := by ext t; ring
    rw [this]; exact (hh2_int.integrableOn.sub (hh_int.integrableOn.const_mul 2)).add (hc_ion 1)
  have huv_int : IntegrableOn (fun t => (K t - I1) * (h t - 1)) (Icc (-1 / 2 : ℝ) (1 / 2)) volume := by
    have : (fun t => (K t - I1) * (h t - 1)) =
        fun t => ((K t * h t - K t) - I1 * h t) + I1 := by ext t; ring
    rw [this]; exact ((hKh_int.integrableOn.sub hK_ion).sub (hh_int.integrableOn.const_mul I1)).add (hc_ion I1)
  have hCS := sq_integral_mul_le hu2_int hv2_int huv_int
  have hInt_uv : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (K t - I1) * (h t - 1) =
      (∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * h t) - I1 := by
    have hexp : (fun t => (K t - I1) * (h t - 1)) =
        fun t => ((K t * h t - K t) - I1 * h t) + I1 * 1 := by ext t; ring
    have h1 : IntegrableOn (fun t => K t * h t - K t) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      hKh_int.integrableOn.sub hK_ion
    have h2 : IntegrableOn (fun t => (K t * h t - K t) - I1 * h t) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      h1.sub (hh_int.integrableOn.const_mul I1)
    rw [hexp, integral_add h2 (hc_ion (I1 * 1)), integral_sub h1 (hh_int.integrableOn.const_mul I1),
      integral_sub hKh_int.integrableOn hK_ion, integral_const_mul, integral_const_mul,
      hK_I1, hh_mass, hvol1]; ring
  have hInt_u2 : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (K t - I1) ^ 2 = VK := by
    have hexp : (fun t => (K t - I1) ^ 2) = fun t => (K t ^ 2 - (2 * I1) * K t) + I1 ^ 2 * 1 := by
      ext t; ring
    have h1 : IntegrableOn (fun t => K t ^ 2 - (2 * I1) * K t) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      hK2_ion.sub (hK_ion.const_mul (2 * I1))
    rw [hexp, integral_add h1 (hc_ion (I1 ^ 2 * 1)), integral_sub hK2_ion (hK_ion.const_mul (2 * I1)),
      integral_const_mul, integral_const_mul, hK_I2, hK_I1, hvol1]; simp only [VK]; ring
  have hInt_v2 : ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), (h t - 1) ^ 2 ≤ M - 1 := by
    have hexp : (fun t => (h t - 1) ^ 2) = fun t => (h t ^ 2 - 2 * h t) + 1 := by ext t; ring
    have h1 : IntegrableOn (fun t => h t ^ 2 - 2 * h t) (Icc (-1 / 2 : ℝ) (1 / 2)) volume :=
      hh2_int.integrableOn.sub (hh_int.integrableOn.const_mul 2)
    rw [hexp, integral_add h1 (hc_ion 1), integral_sub hh2_int.integrableOn (hh_int.integrableOn.const_mul 2),
      integral_const_mul, hh_mass, hvol1]; linarith
  have hVK_nn : 0 ≤ VK := by rw [← hInt_u2]; exact integral_nonneg fun _ => sq_nonneg _
  rw [hInt_uv, hInt_u2] at hCS
  have hCS2 : ((∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * h t) - I1) ^ 2 ≤ VK * (M - 1) :=
    le_trans hCS (mul_le_mul_of_nonneg_left hInt_v2 hVK_nn)
  have hC_le_M : (pC : ℝ) / (qC : ℝ) ≤ M :=
    cert_algebra_bound hP hDr hqC hC_ge1 hG hV hL hQuad hs1_pos
      (Kg := ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * g t)
      (Kh := ∫ t in Icc (-1 / 2 : ℝ) (1 / 2), K t * h t)
      (M := M) hKg_le hgam_le hCS2 hVK_nn
  exact (le_div_iff₀ (sq_pos_of_pos hI_pos)).mp hC_le_M

end MasterTheorem

section KernelCertificate

/-- Tail-recursive list dot product in `ℕ` for fast kernel verification. -/
def dotList : List ℕ → List ℕ → ℕ → ℕ
  | a :: as, b :: bs, acc => dotList as bs (acc + a * b)
  | _, _, acc => acc

lemma dotList_eq_sum (as bs : List ℕ) (acc : ℕ) :
    dotList as bs acc = acc + ∑ j ∈ Finset.range bs.length, as.getD j 0 * bs.getD j 0 := by
  induction bs generalizing as acc with
  | nil => simp [dotList]
  | cons b bs ih =>
    cases as with
    | nil => simp [dotList]
    | cons a as =>
      simp only [dotList, List.length_cons, Finset.sum_range_succ', List.getD_cons_zero,
        List.getD_cons_succ]
      rw [ih as (acc + a * b)]
      omega

/-- Check that `kList` matches `kVal tents` starting at index `d`. -/
def checkK (tents : List (ℕ × ℕ)) : ℕ → List ℕ → Bool
  | _, [] => true
  | d, k :: ks => Nat.beq k (kVal tents d) && checkK tents (d + 1) ks

lemma checkK_sound (tents : List (ℕ × ℕ)) (d : ℕ) (ks : List ℕ)
    (h : checkK tents d ks = true) :
    ∀ j < ks.length, ks.getD j 0 = kVal tents (d + j) := by
  induction ks generalizing d with
  | nil => intro j hj; simp at hj
  | cons k ks ih =>
    simp only [checkK, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      simp only [List.length_cons, Nat.succ_lt_succ_iff] at hj
      simpa [Nat.add_assoc, Nat.add_comm 1 j] using ih (d + 1) h.2 j hj

lemma kVal_eq_zero_of_le (tents : List (ℕ × ℕ)) {N d : ℕ}
    (hm : ∀ p ∈ tents, p.1 ≤ N) (hd : N ≤ d) : kVal tents d = 0 := by
  unfold kVal
  induction tents with
  | nil => simp
  | cons p ps ih =>
    simp only [List.map_cons, List.sum_cons]
    have hp : p.1 ≤ d := le_trans (hm p (by simp)) hd
    rw [Nat.sub_eq_zero_of_le hp, mul_zero, zero_add]
    exact ih fun q hq => hm q (by simp [hq])

lemma kList_getD_eq (tents : List (ℕ × ℕ)) (kList : List ℕ)
    (hk : checkK tents 0 kList = true) (hm : ∀ p ∈ tents, p.1 ≤ kList.length) (d : ℕ) :
    kList.getD d 0 = kVal tents d := by
  by_cases hd : d < kList.length
  · simpa using checkK_sound tents 0 kList hk d hd
  · have hge : kList.length ≤ d := Nat.le_of_not_lt hd
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none hge, Option.getD_none,
      kVal_eq_zero_of_le tents hm hge]

lemma kTail_getD_eq (tents : List (ℕ × ℕ)) (kList kTail : List ℕ)
    (hk : checkK tents 0 kList = true) (ht : kTail = kList.tail)
    (hm : ∀ p ∈ tents, p.1 ≤ kList.length) (d : ℕ) :
    kTail.getD d 0 = kVal tents (d + 1) := by
  subst ht
  cases kList with
  | nil =>
    simp only [List.tail_nil, List.getD_nil]
    exact (kVal_eq_zero_of_le tents hm (Nat.zero_le _)).symm
  | cons k ks =>
    simp only [List.tail_cons]
    have h := kList_getD_eq tents (k :: ks) hk hm (d + 1)
    simpa [List.getD_cons_succ] using h

/-- Tail-recursive list zipper checking `phiMin ≤ Φ(i)` for every knot `i` and accumulating `E_int`. -/
def checkZipper (kList kTail : List ℕ) (phiMin : ℕ) :
    List ℕ → List ℕ → Bool → ℕ → Bool × ℕ
  | left, r :: right, ok, eAcc =>
    let phi := dotList kList (r :: right) 0 + dotList kTail left 0
    checkZipper kList kTail phiMin (r :: left) right (ok && Nat.ble phiMin phi) (eAcc + r * phi)
  | _, [], ok, eAcc => (ok, eAcc)

lemma checkZipper_sound (tents : List (ℕ × ℕ)) (kList kTail rList : List ℕ) (phiMin : ℕ)
    (hk : checkK tents 0 kList = true) (ht : kTail = kList.tail)
    (hm : ∀ p ∈ tents, p.1 ≤ kList.length) :
    ∀ (left right : List ℕ) (ok : Bool) (eAcc : ℕ),
      rList = left.reverse ++ right →
      (∀ i < left.length, phiMin ≤ ∑ j ∈ Finset.range rList.length,
        kVal tents (natDist i j) * rList.getD j 0) →
      eAcc = ∑ i ∈ Finset.range left.length, rList.getD i 0 *
        ∑ j ∈ Finset.range rList.length, kVal tents (natDist i j) * rList.getD j 0 →
      (checkZipper kList kTail phiMin left right ok eAcc).1 = true →
      (∀ i < rList.length, phiMin ≤ ∑ j ∈ Finset.range rList.length,
        kVal tents (natDist i j) * rList.getD j 0) ∧
      (checkZipper kList kTail phiMin left right ok eAcc).2 =
        ∑ i ∈ Finset.range rList.length, rList.getD i 0 *
          ∑ j ∈ Finset.range rList.length, kVal tents (natDist i j) * rList.getD j 0 := by
  intro left right
  induction right generalizing left with
  | nil =>
    intro ok eAcc hcat hphi hE _
    have hlen : rList.length = left.length := by rw [hcat]; simp
    simp only [checkZipper]
    exact ⟨fun i hi => hphi i (hlen ▸ hi), by rw [hE, hlen]⟩
  | cons r right ih =>
    intro ok eAcc hcat hphi hE hres
    set idx := left.length
    have hlen : rList.length = idx + (right.length + 1) := by
      rw [hcat, List.length_append, List.length_reverse, List.length_cons]
    have hphi_eq : dotList kList (r :: right) 0 + dotList kTail left 0 =
        ∑ j ∈ Finset.range rList.length, kVal tents (natDist idx j) * rList.getD j 0 := by
      rw [dotList_eq_sum, dotList_eq_sum, zero_add, zero_add]
      have hR_sum : ∑ d ∈ Finset.range (r :: right).length,
          kList.getD d 0 * (r :: right).getD d 0 =
          ∑ d ∈ Finset.range (right.length + 1),
            kVal tents (natDist idx (idx + d)) * rList.getD (idx + d) 0 := by
        simp only [List.length_cons]
        congr 1; ext d
        rw [kList_getD_eq tents kList hk hm d]
        have hdist : natDist idx (idx + d) = d := by
          rw [natDist_of_le (Nat.le_add_right idx d)]; omega
        have hget : rList.getD (idx + d) 0 = (r :: right).getD d 0 := by
          rw [hcat, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_right (by simp [idx])]
          simp [idx]
        rw [hdist, hget]
      have hL_sum : ∑ d ∈ Finset.range left.length,
          kTail.getD d 0 * left.getD d 0 =
          ∑ j ∈ Finset.range idx, kVal tents (natDist idx j) * rList.getD j 0 := by
        rw [← Finset.sum_range_reflect (fun j => kVal tents (natDist idx j) * rList.getD j 0) idx]
        refine Finset.sum_congr rfl fun d hd => ?_
        rw [Finset.mem_range] at hd
        rw [kTail_getD_eq tents kList kTail hk ht hm d]
        have hdist : natDist idx (idx - 1 - d) = d + 1 := by
          rw [natDist_of_ge (by omega)]; omega
        have hget : rList.getD (idx - 1 - d) 0 = left.getD d 0 := by
          rw [hcat, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
            List.getElem?_append_left (by simp [idx]; omega),
            List.getElem?_reverse (by simp [idx]; omega)]
          have hidx_eq : left.length - 1 - (idx - 1 - d) = d := by omega
          rw [hidx_eq]
        rw [hdist, hget]
      rw [hR_sum, hL_sum, hlen, Finset.sum_range_add _ idx (right.length + 1), add_comm]
    have hr_idx : rList.getD idx 0 = r := by
      rw [hcat, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp [idx])]
      simp [idx]
    have hok_false : ∀ (l2 r2 : List ℕ) (e2 : ℕ),
        (checkZipper kList kTail phiMin l2 r2 false e2).1 = false := by
      intro l2 r2
      induction r2 generalizing l2 with
      | nil => intro e2; rfl
      | cons x xs ih2 => intro e2; exact ih2 (x :: l2) _
    have hok_step : (ok && Nat.ble phiMin (dotList kList (r :: right) 0 + dotList kTail left 0)) = true := by
      cases hval : (ok && Nat.ble phiMin (dotList kList (r :: right) 0 + dotList kTail left 0))
      · simp only [checkZipper] at hres
        rw [hval, hok_false] at hres
        exact absurd hres Bool.false_ne_true
      · rfl
    have hphi_idx : phiMin ≤ ∑ j ∈ Finset.range rList.length,
        kVal tents (natDist idx j) * rList.getD j 0 := by
      rw [← hphi_eq]
      exact Nat.le_of_ble_eq_true (Bool.and_eq_true_iff.mp hok_step).2
    have hcat' : rList = (r :: left).reverse ++ right := by
      rw [hcat, List.reverse_cons, List.append_assoc]; rfl
    have hphi' : ∀ i < (r :: left).length, phiMin ≤ ∑ j ∈ Finset.range rList.length,
        kVal tents (natDist i j) * rList.getD j 0 := by
      intro i hi
      simp only [List.length_cons] at hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
      · exact hphi i hlt
      · rw [heq]; exact hphi_idx
    have hE' : eAcc + r * (dotList kList (r :: right) 0 + dotList kTail left 0) =
        ∑ i ∈ Finset.range (r :: left).length, rList.getD i 0 *
          ∑ j ∈ Finset.range rList.length, kVal tents (natDist i j) * rList.getD j 0 := by
      rw [List.length_cons, Finset.sum_range_succ, ← hE, hphi_eq, ← hr_idx]
    exact ih (r :: left) _ _ hcat' hphi' hE' hres

/-! ### Concrete `P = 256`, 14-tent Certificate Proving `C1a ≥ 6539 / 5000 = 1.3078` -/

set_option maxRecDepth 4000

private def certP : ℕ := 256
private def certDr : ℕ := 1000004
private def certPC : ℕ := 6539
private def certQC : ℕ := 5000
private def certPhiMin : ℕ := 16088583984
private def certEInt : ℕ := 16088741899160656
private def certS1 : ℕ := 5123196
private def certS2 : ℕ := 565524529984

private def certTents : List (ℕ × ℕ) :=
  [(1, 41264), (2, 1680), (4, 2589), (6, 1249), (10, 889), (16, 468), (24, 300), (36, 171), (48, 90), (64, 86), (88, 34), (114, 1), (124, 38), (128, 181)]

private def certKList : List ℕ :=
  [133018, 83978, 76202, 70106, 64010, 60503, 56996, 54738, 52480, 50222, 47964, 46595, 45226, 43857, 42488, 41119, 39750, 38849, 37948, 37047, 36146, 35245, 34344, 33443, 32542, 31941, 31340, 30739, 30138, 29537, 28936, 28335, 27734, 27133, 26532, 25931, 25330, 24900, 24470, 24040, 23610, 23180, 22750, 22320, 21890, 21460, 21030, 20600, 20170, 19830, 19490, 19150, 18810, 18470, 18130, 17790, 17450, 17110, 16770, 16430, 16090, 15750, 15410, 15070, 14730, 14476, 14222, 13968, 13714, 13460, 13206, 12952, 12698, 12444, 12190, 11936, 11682, 11428, 11174, 10920, 10666, 10412, 10158, 9904, 9650, 9396, 9142, 8888, 8634, 8414, 8194, 7974, 7754, 7534, 7314, 7094, 6874, 6654, 6434, 6214, 5994, 5774, 5554, 5334, 5114, 4894, 4674, 4454, 4234, 4014, 3794, 3574, 3354, 3134, 2914, 2695, 2476, 2257, 2038, 1819, 1600, 1381, 1162, 943, 724, 543, 362, 181]

private def certKTail : List ℕ :=
  [83978, 76202, 70106, 64010, 60503, 56996, 54738, 52480, 50222, 47964, 46595, 45226, 43857, 42488, 41119, 39750, 38849, 37948, 37047, 36146, 35245, 34344, 33443, 32542, 31941, 31340, 30739, 30138, 29537, 28936, 28335, 27734, 27133, 26532, 25931, 25330, 24900, 24470, 24040, 23610, 23180, 22750, 22320, 21890, 21460, 21030, 20600, 20170, 19830, 19490, 19150, 18810, 18470, 18130, 17790, 17450, 17110, 16770, 16430, 16090, 15750, 15410, 15070, 14730, 14476, 14222, 13968, 13714, 13460, 13206, 12952, 12698, 12444, 12190, 11936, 11682, 11428, 11174, 10920, 10666, 10412, 10158, 9904, 9650, 9396, 9142, 8888, 8634, 8414, 8194, 7974, 7754, 7534, 7314, 7094, 6874, 6654, 6434, 6214, 5994, 5774, 5554, 5334, 5114, 4894, 4674, 4454, 4234, 4014, 3794, 3574, 3354, 3134, 2914, 2695, 2476, 2257, 2038, 1819, 1600, 1381, 1162, 943, 724, 543, 362, 181]

private def certRList : List ℕ :=
  [
  26941, 16992, 12126, 9501, 8625, 7733, 7278, 6647, 6145, 5834, 5789, 5516,
  5229, 4983, 4812, 4712, 4721, 4589, 4436, 4299, 4193, 4102, 4037, 4004,
  4031, 3966, 3883, 3801, 3730, 3665, 3609, 3559, 3517, 3483, 3461, 3455,
  3480, 3450, 3408, 3367, 3333, 3300, 3270, 3242, 3218, 3198, 3185, 3181,
  3193, 3175, 3151, 3127, 3107, 3087, 3069, 3052, 3037, 3025, 3015, 3006,
  3000, 2996, 2997, 3005, 3028, 3022, 3008, 2994, 2982, 2970, 2960, 2950,
  2942, 2934, 2927, 2920, 2913, 2908, 2903, 2900, 2897, 2895, 2893, 2893,
  2893, 2895, 2899, 2906, 2920, 2922, 2921, 2920, 2920, 2920, 2920, 2921,
  2923, 2926, 2929, 2933, 2937, 2943, 2948, 2955, 2961, 2968, 2975, 2983,
  2992, 3001, 3012, 3024, 3037, 3049, 3063, 3077, 3094, 3111, 3130, 3149,
  3171, 3196, 3224, 3257, 3299, 3331, 3370, 3419, 3482, 3419, 3370, 3331,
  3299, 3257, 3224, 3196, 3171, 3149, 3130, 3111, 3094, 3077, 3063, 3049,
  3037, 3024, 3012, 3001, 2992, 2983, 2975, 2968, 2961, 2955, 2948, 2943,
  2937, 2933, 2929, 2926, 2923, 2921, 2920, 2920, 2920, 2920, 2921, 2922,
  2920, 2906, 2899, 2895, 2893, 2893, 2893, 2895, 2897, 2900, 2903, 2908,
  2913, 2920, 2927, 2934, 2942, 2950, 2960, 2970, 2982, 2994, 3008, 3022,
  3028, 3005, 2997, 2996, 3000, 3006, 3015, 3025, 3037, 3052, 3069, 3087,
  3107, 3127, 3151, 3175, 3193, 3181, 3185, 3198, 3218, 3242, 3270, 3300,
  3333, 3367, 3408, 3450, 3480, 3455, 3461, 3483, 3517, 3559, 3609, 3665,
  3730, 3801, 3883, 3966, 4031, 4004, 4037, 4102, 4193, 4299, 4436, 4589,
  4721, 4712, 4812, 4983, 5229, 5516, 5789, 5834, 6145, 6647, 7278, 7733,
  8625, 9501, 12126, 16992, 26941
  ]

private def verifyZipper : Bool :=
  let res := checkZipper certKList certKTail certPhiMin [] certRList true 0
  checkK certTents 0 certKList && res.1 && Nat.beq res.2 certEInt

private theorem cert_zipper_ok : verifyZipper = true := rfl

private theorem cert_kTail_eq : certKTail = certKList.tail := rfl

private theorem cert_rList_len : certRList.length = certP + 1 := rfl

private theorem cert_tents_valid :
    (certTents.all fun p => Nat.ble 1 p.1 && Nat.ble p.1 certKList.length) = true := rfl

private theorem cert_s1_eq : certS1 = (certTents.map fun p => p.2 * p.1 * p.1).sum := rfl

private theorem cert_s2_eq : certS2 = s2Nat certTents := rfl

private theorem cert_ineq_G : certEInt ≤ 2 * certDr * certPhiMin := by decide

private theorem cert_ineq_V : 3 * certS1 ^ 2 ≤ 2 * certP * certS2 := by decide

private theorem cert_ineq_L :
    (certPC + certQC) * certS1 * certDr ^ 2 ≤
      4 * certP * certQC * (2 * certDr * certPhiMin - certEInt) := by decide

private theorem cert_ineq_Quad :
    (2 * certP * certS2 - 3 * certS1 ^ 2) * (certPC - certQC) * certQC * certDr ^ 4 ≤
      3 * (4 * certP * certQC * (2 * certDr * certPhiMin - certEInt) -
        (certPC + certQC) * certS1 * certDr ^ 2) ^ 2 := by decide

/-- Unconditional pure-kernel lower bound `1.3078 ≤ C1a` via a 14-tent positive mixture on `P = 256`. -/
theorem autoconvolution_ge_13078 ⦃f : ℝ → ℝ⦄ (hf_nonneg : 0 ≤ f) (hf : MemLp f 2 volume) :
    (1.3078 : ℝ) * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
      sSup {y : ℝ | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∫ x : ℝ, f (t - x) * f x = y} := by
  have h13078 : (1.3078 : ℝ) = (certPC : ℝ) / (certQC : ℝ) := by
    simp only [certPC, certQC]; norm_num
  rw [h13078]
  have hv := cert_zipper_ok
  simp only [verifyZipper, Bool.and_eq_true] at hv
  have hk_ok : checkK certTents 0 certKList = true := hv.1.1
  have hres1 : (checkZipper certKList certKTail certPhiMin [] certRList true 0).1 = true := hv.1.2
  have hres2 : (checkZipper certKList certKTail certPhiMin [] certRList true 0).2 = certEInt :=
    Nat.eq_of_beq_eq_true hv.2
  have htents : ∀ p ∈ certTents, 0 < p.1 ∧ p.1 ≤ certKList.length := by
    intro p hp
    have hall := List.all_eq_true.mp cert_tents_valid p hp
    simp only [Bool.and_eq_true] at hall
    exact ⟨Nat.le_of_ble_eq_true hall.1, Nat.le_of_ble_eq_true hall.2⟩
  have hklen_le_P : certKList.length ≤ certP := by decide
  have hzip := checkZipper_sound certTents certKList certKTail certRList certPhiMin
    hk_ok cert_kTail_eq (fun p hp => (htents p hp).2) [] certRList true 0
    (by simp) (by intro i hi; simp at hi) (by simp) hres1
  have hphi : ∀ i < certP + 1, certPhiMin ≤ ∑ j ∈ Finset.range (certP + 1),
      kVal certTents (natDist i j) * certRList.getD j 0 := by
    intro i hi
    simpa only [cert_rList_len] using hzip.1 i (cert_rList_len ▸ hi)
  have hE : certEInt = ∑ i ∈ Finset.range (certP + 1), certRList.getD i 0 *
      ∑ j ∈ Finset.range (certP + 1), kVal certTents (natDist i j) * certRList.getD j 0 := by
    rw [← hres2]
    simpa only [cert_rList_len] using hzip.2
  exact autoconvolution_lower_bound_of_cert
    (P := certP) (Dr := certDr) (pC := certPC) (qC := certQC)
    (phiMin := certPhiMin) (eInt := certEInt) (s1 := certS1) (s2 := certS2)
    (tents := certTents) (rList := certRList)
    (by decide) (by decide) (by decide) (by decide)
    (fun p hp => (htents p hp).1) (fun p hp => le_trans (htents p hp).2 hklen_le_P)
    cert_s1_eq cert_s2_eq hphi hE
    cert_ineq_G cert_ineq_V cert_ineq_L cert_ineq_Quad (by decide)
    hf_nonneg hf

end KernelCertificate


/-- The defining set of Tao's optimization constant `C1a` is bounded above (by `2`),
witnessed by the indicator function of `[-1/4, 1/4]`. -/
theorem bddAbove_c1a_set :
    BddAbove {C : ℝ | ∀ ⦃f : ℝ → ℝ⦄, 0 ≤ f → MemLp f 2 volume →
      C * (∫ x in (-1 / 4 : ℝ)..(1 / 4), f x) ^ 2 ≤
        sSup {y : ℝ | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∫ x : ℝ, f (t - x) * f x = y}} := by
  refine ⟨2, ?_⟩
  intro C hC
  let f : ℝ → ℝ := (Icc (-1 / 4 : ℝ) (1 / 4)).indicator (fun _ => (1 : ℝ))
  have hf_nn : 0 ≤ f := fun x => indicator_nonneg (fun _ _ => zero_le_one) x
  have hf_le1 : ∀ x, f x ≤ 1 := fun x => by
    by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
    · simp only [f, indicator_of_mem hx]; exact le_rfl
    · simp only [f, indicator_of_notMem hx]; norm_num
  have hf_memLp : MemLp f 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc (1 : ℝ) (Or.inr isCompact_Icc.measure_lt_top.ne)
  have hf_int : Integrable f volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr
      (integrableOn_const (hs := isCompact_Icc.measure_lt_top.ne))
  have hf_mass : ∫ x : ℝ, f x = 1 / 2 := by
    rw [integral_indicator measurableSet_Icc, setIntegral_const, smul_eq_mul, mul_one,
      Measure.real, Real.volume_Icc]
    norm_num
  have hf_iv : ∫ x in (-1 / 4 : ℝ)..(1 / 4), f x = 1 / 2 := by
    rw [intervalIntegral.integral_of_le (by norm_num : (-1 / 4 : ℝ) ≤ 1 / 4),
      setIntegral_congr_set Ioc_ae_eq_Icc, ← integral_indicator measurableSet_Icc]
    have hself : (Icc (-1 / 4 : ℝ) (1 / 4)).indicator f = f := by
      ext x
      by_cases hx : x ∈ Icc (-1 / 4 : ℝ) (1 / 4)
      · rw [indicator_of_mem hx]
      · simp only [f, indicator_of_notMem hx]
    rw [hself, hf_mass]
  have hsup_le : sSup {y : ℝ | ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), ∫ x : ℝ, f (t - x) * f x = y} ≤
      1 / 2 := by
    refine csSup_le ⟨∫ x : ℝ, f (0 - x) * f x, 0, ⟨by norm_num, by norm_num⟩, rfl⟩ ?_
    rintro y ⟨t, _, rfl⟩
    have hmul_int : Integrable (fun x => f (t - x) * f x) volume :=
      (hf_memLp.comp_measurePreserving (Measure.measurePreserving_sub_left volume t)).integrable_mul hf_memLp
    calc ∫ x : ℝ, f (t - x) * f x ≤ ∫ x : ℝ, f x :=
          integral_mono hmul_int hf_int fun x =>
            mul_le_of_le_one_left (hf_nn x) (hf_le1 (t - x))
      _ = 1 / 2 := hf_mass
  have hC_spec := hC hf_nn hf_memLp
  rw [hf_iv] at hC_spec
  linarith

end AutoconvolutionLowerBound
