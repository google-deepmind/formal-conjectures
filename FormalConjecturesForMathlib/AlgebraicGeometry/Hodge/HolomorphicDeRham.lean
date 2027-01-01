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
/- Adapted from https://github.com/hodge-computer/statement (Apache-2.0). -/
module

public import FormalConjecturesForMathlib.AlgebraicGeometry.Hodge.ProjectiveVariety
public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.Analysis.Calculus.ImplicitContDiff
public import Mathlib.Analysis.Calculus.DifferentialForm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import Mathlib.Topology.Sheaves.Abelian
public import Mathlib.CategoryTheory.Sites.Abelian
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Sites.ConstantSheaf
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.Algebra.Category.Grp.Limits
public import Mathlib.Algebra.Category.Grp.Abelian
public import Mathlib.Algebra.Homology.Embedding.CochainComplex

/-!
# Holomorphic de Rham Complex on Smooth Projective Complex Varieties

This file constructs the sheaf complex of holomorphic differential forms `Ω^{•,hol}_{X^an}`
on any smooth projective complex variety `X : SmoothProjectiveVariety N d`, directly via
basic (`ℂˣ`-invariant, horizontal) locally-holomorphic differential forms on the affine cone
`X̂ ⊂ ℂ^{N+1} \ {0}`, together with:
- the canonical cone tangent space `X.coneTangentSpace` and its dimension `d + 1`,
- the holomorphic `p`-form sheaves `holFormSheaf X p`,
- the exterior derivative `holExtDeriv X p` with `d ∘ d = 0` and `ℂ`-linearity,
- the cochain complex `holDeRhamComplex X`, its `ℂ`-action `holDeRhamSmul X`,
  the constant-sheaf inclusion `constToHolDeRham X`, and degree vanishing outside `[0, d]`.
-/

@[expose] public section

namespace AlgebraicGeometry.Hodge

open Set Filter Metric Topology TopologicalSpace CategoryTheory Opposite
open scoped Real ZeroObject

/- ### Multivariable holomorphic regularity -/

private lemma add_smul_mem_closedBall_three {n : ℕ} {z₀ z v : Fin n → ℂ} {w : ℂ} {r : ℝ}
    (hr : 0 ≤ r) (hz : z ∈ closedBall z₀ (2 * r)) (hv : ‖v‖ ≤ 1) (hw : w ∈ closedBall (0 : ℂ) r) :
    z + w • v ∈ closedBall z₀ (3 * r) := by
  rw [mem_closedBall, dist_eq_norm] at hz hw ⊢
  rw [sub_zero] at hw
  have hstep : z + w • v - z₀ = (z - z₀) + w • v := by abel
  rw [hstep]
  calc ‖(z - z₀) + w • v‖
      ≤ ‖z - z₀‖ + ‖w • v‖ := norm_add_le _ _
    _ = ‖z - z₀‖ + ‖w‖ * ‖v‖ := by rw [norm_smul]
    _ ≤ 2 * r + r * 1 := by gcongr
    _ = 3 * r := by ring

private lemma add_circleMap_smul_mem_closedBall_two {n : ℕ} {z₀ z v : Fin n → ℂ} {r : ℝ}
    (hr : 0 < r) (hz : z ∈ ball z₀ r) (hv : ‖v‖ ≤ 1) (θ : ℝ) :
    z + circleMap 0 r θ • v ∈ closedBall z₀ (2 * r) := by
  rw [mem_ball, dist_eq_norm] at hz
  rw [mem_closedBall, dist_eq_norm]
  have hstep : z + circleMap 0 r θ • v - z₀ = (z - z₀) + circleMap 0 r θ • v := by abel
  rw [hstep]
  have hcm : ‖circleMap 0 r θ‖ = r := by simp [norm_circleMap_zero, abs_of_pos hr]
  calc ‖(z - z₀) + circleMap 0 r θ • v‖
      ≤ ‖z - z₀‖ + ‖circleMap 0 r θ • v‖ := norm_add_le _ _
    _ = ‖z - z₀‖ + ‖circleMap 0 r θ‖ * ‖v‖ := by rw [norm_smul]
    _ ≤ r + r * 1 := by rw [hcm]; gcongr
    _ = 2 * r := by ring

private lemma cauchy_fderiv_eq_circleIntegral {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) {f : (Fin n → ℂ) → F}
    (hf : DifferentiableOn ℂ f W) {z₀ z v : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (h3r : closedBall z₀ (3 * r) ⊆ W) (hz : z ∈ closedBall z₀ (2 * r)) (hv : ‖v‖ ≤ 1) :
    ∮ w in C(0, r), (1 / w ^ 2) • f (z + w • v) = (2 * Real.pi * Complex.I) • fderiv ℂ f z v := by
  have hg : DifferentiableOn ℂ (fun w : ℂ => f (z + w • v)) (closedBall (0 : ℂ) r) := by
    intro w hw
    have hzw : z + w • v ∈ W := h3r (add_smul_mem_closedBall_three hr.le hz hv hw)
    have hf_at : DifferentiableAt ℂ f (z + w • v) := hf.differentiableAt (hW.mem_nhds hzw)
    have hlin : DifferentiableAt ℂ (fun u : ℂ => z + u • v) w :=
      (differentiableAt_const z).add (differentiableAt_id.smul_const v)
    exact (hf_at.comp w hlin).differentiableWithinAt
  have hci := hg.deriv_eq_smul_circleIntegral hr
  simp only [sub_zero] at hci
  have hderiv : deriv (fun w : ℂ => f (z + w • v)) 0 = fderiv ℂ f z v := by
    have hzW : z ∈ W := h3r (closedBall_subset_closedBall (by linarith) hz)
    have hf_at : HasFDerivAt f (fderiv ℂ f z) (z + (0 : ℂ) • v) := by
      simpa using (hf.differentiableAt (hW.mem_nhds hzW)).hasFDerivAt
    have hlin : HasDerivAt (fun w : ℂ => z + w • v) v 0 := by
      have h1 : HasDerivAt (fun w : ℂ => w • v) v 0 := by
        simpa using (hasDerivAt_id (0 : ℂ)).smul_const v
      exact h1.const_add z
    have hcomp : HasDerivAt (fun w : ℂ => f (z + w • v)) (fderiv ℂ f z v) 0 :=
      hf_at.comp_hasDerivAt (0 : ℂ) hlin
    exact hcomp.deriv
  rwa [hderiv] at hci

private lemma norm_fderiv_le_of_norm_le_closedBall {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) {f : (Fin n → ℂ) → F}
    (hf : DifferentiableOn ℂ f W) {z₀ : Fin n → ℂ} {r M : ℝ} (hr : 0 < r) (hM0 : 0 ≤ M)
    (h3r : closedBall z₀ (3 * r) ⊆ W) (hM : ∀ z ∈ closedBall z₀ (3 * r), ‖f z‖ ≤ M)
    {z : Fin n → ℂ} (hz : z ∈ closedBall z₀ (2 * r)) :
    ‖fderiv ℂ f z‖ ≤ M / r := by
  refine ContinuousLinearMap.opNorm_le_bound _ (div_nonneg hM0 hr.le) fun v => ?_
  by_cases hv0 : v = 0
  · simp [hv0]
  · have hvpos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    set u : Fin n → ℂ := ((‖v‖ : ℂ)⁻¹) • v
    have hu_norm : ‖u‖ ≤ 1 := by
      rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvpos.le,
        inv_mul_cancel₀ hvpos.ne']
    have hci := cauchy_fderiv_eq_circleIntegral hW hf hr h3r hz hu_norm
    have hle : ‖∮ w in C(0, r), (1 / w ^ 2) • f (z + w • u)‖ ≤
        2 * Real.pi * r * (M / r ^ 2) := by
      refine circleIntegral.norm_integral_le_of_norm_le_const hr.le ?_
      intro w hw
      rw [Metric.mem_sphere, dist_zero_right] at hw
      have hw_cb : w ∈ closedBall (0 : ℂ) r := by
        rw [mem_closedBall, dist_zero_right, hw]
      rw [norm_smul, one_div, norm_inv, norm_pow, hw]
      calc (r ^ 2)⁻¹ * ‖f (z + w • u)‖
          ≤ (r ^ 2)⁻¹ * M := by
            gcongr; exact hM _ (add_smul_mem_closedBall_three hr.le hz hu_norm hw_cb)
        _ = M / r ^ 2 := by ring
    rw [hci, norm_smul] at hle
    have h2pi_norm : ‖(2 * (Real.pi : ℂ) * Complex.I)‖ = 2 * Real.pi := by
      rw [norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_ofNat, Complex.norm_real,
        Real.norm_of_nonneg Real.pi_pos.le]
    rw [h2pi_norm] at hle
    have hu_bound : ‖fderiv ℂ f z u‖ ≤ M / r := by
      have h2pi_pos : 0 < 2 * Real.pi := Real.two_pi_pos
      have hr_ne : r ≠ 0 := hr.ne'
      have hstep : 2 * Real.pi * ‖fderiv ℂ f z u‖ ≤ 2 * Real.pi * (M / r) := by
        calc 2 * Real.pi * ‖fderiv ℂ f z u‖
            ≤ 2 * Real.pi * r * (M / r ^ 2) := hle
          _ = 2 * Real.pi * (M / r) := by field_simp [hr_ne]
      exact le_of_mul_le_mul_left hstep h2pi_pos
    have hscale : fderiv ℂ f z u = ((‖v‖ : ℂ)⁻¹) • fderiv ℂ f z v := map_smul _ _ _
    rw [hscale, norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hvpos.le] at hu_bound
    calc ‖fderiv ℂ f z v‖
        = ‖v‖ * (‖v‖⁻¹ * ‖fderiv ℂ f z v‖) := by field_simp [hvpos.ne']
      _ ≤ ‖v‖ * (M / r) := by gcongr
      _ = M / r * ‖v‖ := mul_comm _ _

private lemma clm_eq_sum_smulRightL {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] (L : (Fin n → ℂ) →L[ℂ] F) :
    L = ∑ j : Fin n,
      ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) F
        (ContinuousLinearMap.proj j) (L (Pi.single j 1)) := by
  ext w
  rw [FunLike.coe_sum, Finset.sum_apply]
  have hw : w = ∑ j : Fin n, w j • Pi.single j (1 : ℂ) := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hw, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_smul]
  rfl

private lemma aestronglyMeasurable_fderiv_circleMap {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F]
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) {f : (Fin n → ℂ) → F}
    (hf : DifferentiableOn ℂ f W) {z₀ v : Fin n → ℂ} {r : ℝ} (hr : 0 < r)
    (h3r : closedBall z₀ (3 * r) ⊆ W) (hv : ‖v‖ ≤ 1)
    (μ : MeasureTheory.Measure ℝ) :
    MeasureTheory.AEStronglyMeasurable
      (fun θ : ℝ => fderiv ℂ f (z₀ + circleMap 0 r θ • v)) μ := by
  have hcoord_meas : ∀ j : Fin n,
      MeasureTheory.AEStronglyMeasurable
        (fun θ : ℝ => fderiv ℂ f (z₀ + circleMap 0 r θ • v) (Pi.single j 1)) μ := by
    intro j
    let δ : ℕ → ℂ := fun k => (((r / (2 * ((k : ℝ) + 1))) : ℝ) : ℂ)
    have hδ_pos : ∀ k : ℕ, 0 < r / (2 * ((k : ℝ) + 1)) := fun k => by positivity
    have hδ_ne : ∀ k : ℕ, δ k ≠ 0 := fun k => Complex.ofReal_ne_zero.mpr (hδ_pos k).ne'
    have hδ_le : ∀ k : ℕ, ‖δ k‖ ≤ r := fun k => by
      rw [Complex.norm_real, Real.norm_of_nonneg (hδ_pos k).le]
      have h1 : (1 : ℝ) ≤ 2 * ((k : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) k]
      exact div_le_self hr.le h1
    have hδ_tendsto : Tendsto δ atTop (𝓝 (0 : ℂ)) := by
      have hreal : Tendsto (fun k : ℕ => r / (2 * ((k : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
        have h1 : Tendsto (fun k : ℕ => 2 * ((k : ℝ) + 1)) atTop atTop :=
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop (by norm_num)
        exact tendsto_const_nhds.div_atTop h1
      have hcomp := (Complex.continuous_ofReal.tendsto 0).comp hreal
      simpa [δ, Function.comp_def, Complex.ofReal_zero] using hcomp
    let seq : ℕ → ℝ → F := fun k θ =>
      (δ k)⁻¹ • (f (z₀ + circleMap 0 r θ • v + δ k • Pi.single j 1) -
        f (z₀ + circleMap 0 r θ • v))
    have hseq_meas : ∀ k : ℕ, MeasureTheory.AEStronglyMeasurable (seq k) μ := by
      intro k
      refine Continuous.aestronglyMeasurable ?_
      have harg1 : Continuous (fun θ : ℝ => z₀ + circleMap 0 r θ • v + δ k • Pi.single j 1) :=
        (continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)).add
          continuous_const
      have harg2 : Continuous (fun θ : ℝ => z₀ + circleMap 0 r θ • v) :=
        continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)
      have hcont1 : Continuous (fun θ : ℝ =>
          f (z₀ + circleMap 0 r θ • v + δ k • Pi.single j 1)) := by
        refine continuous_iff_continuousAt.mpr fun θ => ?_
        have hpt : z₀ + circleMap 0 r θ • v + δ k • Pi.single j 1 ∈ W := by
          apply h3r
          apply add_smul_mem_closedBall_three hr.le
            (add_circleMap_smul_mem_closedBall_two hr (mem_ball_self hr) hv θ)
          · simp [Pi.norm_single]
          · rw [mem_closedBall, dist_zero_right]; exact hδ_le k
        have hfat : ContinuousAt f (z₀ + circleMap 0 r θ • v + δ k • Pi.single j 1) :=
          (hf.differentiableAt (hW.mem_nhds hpt)).continuousAt
        exact ContinuousAt.comp (g := f) hfat harg1.continuousAt
      have hcont2 : Continuous (fun θ : ℝ => f (z₀ + circleMap 0 r θ • v)) := by
        refine continuous_iff_continuousAt.mpr fun θ => ?_
        have hpt : z₀ + circleMap 0 r θ • v ∈ W :=
          h3r (closedBall_subset_closedBall (by linarith)
            (add_circleMap_smul_mem_closedBall_two hr (mem_ball_self hr) hv θ))
        have hfat : ContinuousAt f (z₀ + circleMap 0 r θ • v) :=
          (hf.differentiableAt (hW.mem_nhds hpt)).continuousAt
        exact ContinuousAt.comp (g := f) hfat harg2.continuousAt
      exact (hcont1.sub hcont2).const_smul (δ k)⁻¹
    have hseq_lim : ∀ θ : ℝ,
        Tendsto (fun k => seq k θ) atTop
          (𝓝 (fderiv ℂ f (z₀ + circleMap 0 r θ • v) (Pi.single j 1))) := by
      intro θ
      set x := z₀ + circleMap 0 r θ • v
      set ej : Fin n → ℂ := Pi.single j (1 : ℂ)
      have hxW : x ∈ W :=
        h3r (closedBall_subset_closedBall (by linarith)
          (add_circleMap_smul_mem_closedBall_two hr (mem_ball_self hr) hv θ))
      have hfx : HasFDerivAt f (fderiv ℂ f x) (x + (0 : ℂ) • ej) := by
        simpa using (hf.differentiableAt (hW.mem_nhds hxW)).hasFDerivAt
      have hlin : HasDerivAt (fun w : ℂ => x + w • ej) ej 0 := by
        have h1 : HasDerivAt (fun w : ℂ => w • ej) ej 0 := by
          simpa using (hasDerivAt_id (0 : ℂ)).smul_const ej
        exact h1.const_add x
      have hcomp : HasDerivAt (fun w : ℂ => f (x + w • ej)) (fderiv ℂ f x ej) 0 :=
        hfx.comp_hasDerivAt (0 : ℂ) hlin
      have hslope := hcomp.tendsto_slope_zero
      have hδ_nhds : Tendsto δ atTop (𝓝[≠] (0 : ℂ)) :=
        tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hδ_tendsto
          (Filter.Eventually.of_forall hδ_ne)
      simpa [seq, slope_def_field, x, ej, zero_smul, add_zero, Function.comp_def] using
        hslope.comp hδ_nhds
    exact aestronglyMeasurable_of_tendsto_ae atTop hseq_meas
      (Filter.Eventually.of_forall hseq_lim)
  have hfun : (fun θ : ℝ => fderiv ℂ f (z₀ + circleMap 0 r θ • v)) =
      fun θ : ℝ => ∑ j : Fin n,
        ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) F
          (ContinuousLinearMap.proj j) (fderiv ℂ f (z₀ + circleMap 0 r θ • v) (Pi.single j 1)) :=
    funext fun θ => clm_eq_sum_smulRightL _
  rw [hfun]
  refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ => ?_
  exact (ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) F
    (ContinuousLinearMap.proj j)).continuous.comp_aestronglyMeasurable (hcoord_meas j)

private lemma differentiableAt_fderiv_apply_of_differentiableOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) {f : (Fin n → ℂ) → F}
    (hf : DifferentiableOn ℂ f W) {z₀ v : Fin n → ℂ} {r M : ℝ}
    (hr : 0 < r) (hM0 : 0 ≤ M) (h3r : closedBall z₀ (3 * r) ⊆ W)
    (hM : ∀ z ∈ closedBall z₀ (3 * r), ‖f z‖ ≤ M) (hv : ‖v‖ ≤ 1) :
    DifferentiableAt ℂ (fun z => fderiv ℂ f z v) z₀ := by
  let μ : MeasureTheory.Measure ℝ := MeasureTheory.volume.restrict (Set.Ioc 0 (2 * Real.pi))
  let c : ℝ → ℂ := fun θ =>
    (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * (deriv (circleMap 0 r) θ * (1 / (circleMap 0 r θ) ^ 2))
  have hcm_ne : ∀ θ : ℝ, circleMap 0 r θ ≠ 0 := by
    intro θ
    simp [circleMap, hr.ne', Complex.exp_ne_zero]
  have hc_eq : ∀ θ : ℝ, c θ = (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
      ((circleMap 0 r θ * Complex.I) * (1 / (circleMap 0 r θ) ^ 2)) := by
    intro θ
    simp [c, deriv_circleMap]
  have hc_cont : Continuous c := by
    rw [show c = fun θ => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ *
        ((circleMap 0 r θ * Complex.I) * (1 / (circleMap 0 r θ) ^ 2)) from funext hc_eq]
    fun_prop (disch := intro θ; exact pow_ne_zero 2 (hcm_ne θ))
  have hc_norm : ∀ θ : ℝ, ‖c θ‖ = (2 * Real.pi * r)⁻¹ := by
    intro θ
    have hcm : ‖circleMap 0 r θ‖ = r := by
      simp [norm_circleMap_zero, abs_of_pos hr]
    simp only [hc_eq θ, norm_mul, norm_inv, one_div, norm_pow, Complex.norm_I, mul_one,
      Complex.norm_ofNat, Complex.norm_real, Real.norm_of_nonneg Real.pi_pos.le, hcm]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    have hr_ne : r ≠ 0 := hr.ne'
    field_simp [hpi, hr_ne]
  let G : (Fin n → ℂ) → ℝ → F := fun z θ => c θ • f (z + circleMap 0 r θ • v)
  let G' : (Fin n → ℂ) → ℝ → ((Fin n → ℂ) →L[ℂ] F) :=
    fun z θ => c θ • fderiv ℂ f (z + circleMap 0 r θ • v)
  have hball_eq : ∀ z ∈ ball z₀ r, fderiv ℂ f z v = ∫ θ, G z θ ∂μ := by
    intro z hz
    have hz2 : z ∈ closedBall z₀ (2 * r) := by
      rw [mem_ball] at hz; rw [mem_closedBall]; linarith
    have hci := cauchy_fderiv_eq_circleIntegral hW hf hr h3r hz2 hv
    have h2pi_ne : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_pos.ne', Complex.I_ne_zero]
    have hinv : fderiv ℂ f z v =
        (2 * (Real.pi : ℂ) * Complex.I)⁻¹ • ∮ w in C(0, r), (1 / w ^ 2) • f (z + w • v) := by
      rw [hci, inv_smul_smul₀ h2pi_ne]
    rw [hinv, circleIntegral, intervalIntegral.integral_of_le Real.two_pi_pos.le,
      ← MeasureTheory.integral_smul]
    refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun θ => ?_)
    simp [G, c, smul_smul]
  have hG_cont : ∀ z ∈ ball z₀ r, Continuous (G z) := by
    intro z hz
    have harg : Continuous (fun θ : ℝ => z + circleMap 0 r θ • v) :=
      continuous_const.add ((continuous_circleMap 0 r).smul continuous_const)
    have hcont_f : Continuous (fun θ : ℝ => f (z + circleMap 0 r θ • v)) := by
      refine continuous_iff_continuousAt.mpr fun θ => ?_
      have hpt : z + circleMap 0 r θ • v ∈ W :=
        h3r (closedBall_subset_closedBall (by linarith)
          (add_circleMap_smul_mem_closedBall_two hr hz hv θ))
      have hfat : ContinuousAt f (z + circleMap 0 r θ • v) :=
        (hf.differentiableAt (hW.mem_nhds hpt)).continuousAt
      exact ContinuousAt.comp (g := f) hfat harg.continuousAt
    exact hc_cont.smul hcont_f
  have hF_meas : ∀ᶠ z in 𝓝 z₀, MeasureTheory.AEStronglyMeasurable (G z) μ :=
    Filter.eventually_of_mem (ball_mem_nhds z₀ hr) fun z hz =>
      (hG_cont z hz).aestronglyMeasurable
  have hF_int : MeasureTheory.Integrable (G z₀) μ :=
    ((hG_cont z₀ (mem_ball_self hr)).continuousOn.integrableOn_Icc).mono_set
      Set.Ioc_subset_Icc_self
  have hF'_meas : MeasureTheory.AEStronglyMeasurable (G' z₀) μ :=
    hc_cont.aestronglyMeasurable.smul
      (aestronglyMeasurable_fderiv_circleMap hW hf hr h3r hv μ)
  have h_bound : ∀ᵐ θ ∂μ, ∀ z ∈ ball z₀ r, ‖G' z θ‖ ≤ (2 * Real.pi * r)⁻¹ * (M / r) := by
    refine Filter.Eventually.of_forall fun θ z hz => ?_
    dsimp [G']
    rw [norm_smul, hc_norm]
    gcongr
    exact norm_fderiv_le_of_norm_le_closedBall hW hf hr hM0 h3r hM
      (add_circleMap_smul_mem_closedBall_two hr hz hv θ)
  have hbound_int : MeasureTheory.Integrable (fun _ : ℝ => (2 * Real.pi * r)⁻¹ * (M / r)) μ :=
    MeasureTheory.integrable_const _
  have h_diff : ∀ᵐ θ ∂μ, ∀ z ∈ ball z₀ r, HasFDerivAt (G · θ) (G' z θ) z := by
    refine Filter.Eventually.of_forall fun θ z hz => ?_
    have hpt : z + circleMap 0 r θ • v ∈ W :=
      h3r (closedBall_subset_closedBall (by linarith)
        (add_circleMap_smul_mem_closedBall_two hr hz hv θ))
    have hfat : HasFDerivAt f (fderiv ℂ f (z + circleMap 0 r θ • v)) (z + circleMap 0 r θ • v) :=
      (hf.differentiableAt (hW.mem_nhds hpt)).hasFDerivAt
    have htrans : HasFDerivAt (fun w : Fin n → ℂ => w + circleMap 0 r θ • v)
        (ContinuousLinearMap.id ℂ _) z :=
      (hasFDerivAt_id z).add_const (circleMap 0 r θ • v)
    have hcomp : HasFDerivAt (fun w : Fin n → ℂ => f (w + circleMap 0 r θ • v))
        (fderiv ℂ f (z + circleMap 0 r θ • v)) z := by
      simpa [Function.comp_def] using hfat.comp z htrans
    exact hcomp.const_smul (c θ)
  have hint_diff : DifferentiableAt ℂ (fun z => ∫ θ, G z θ ∂μ) z₀ :=
    (hasFDerivAt_integral_of_dominated_of_fderiv_le (ball_mem_nhds z₀ hr)
      hF_meas hF_int hF'_meas h_bound hbound_int h_diff).differentiableAt
  have hev : (fun z => fderiv ℂ f z v) =ᶠ[𝓝 z₀] (fun z => ∫ θ, G z θ ∂μ) :=
    Filter.eventually_of_mem (ball_mem_nhds z₀ hr) hball_eq
  exact hint_diff.congr_of_eventuallyEq hev

/-- A function `f : (Fin n → ℂ) → F` that is complex-differentiable on an open set `W` has
complex-differentiable Fréchet derivative `fderiv ℂ f` on `W`. -/
theorem differentiableOn_fderiv_of_differentiableOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) {f : (Fin n → ℂ) → F}
    (hf : DifferentiableOn ℂ f W) :
    DifferentiableOn ℂ (fderiv ℂ f) W := by
  intro z₀ hz₀
  refine DifferentiableAt.differentiableWithinAt ?_
  obtain ⟨R, hR, hRsub⟩ := Metric.isOpen_iff.mp hW z₀ hz₀
  let r : ℝ := R / 4
  have hr : 0 < r := by positivity
  have h3r_sub : closedBall z₀ (3 * r) ⊆ W := fun z hz => by
    apply hRsub
    rw [mem_ball]
    rw [mem_closedBall] at hz
    dsimp [r] at hz
    linarith
  obtain ⟨M₀, hM₀⟩ :=
    (isCompact_closedBall z₀ (3 * r)).exists_bound_of_continuousOn (hf.continuousOn.mono h3r_sub)
  set M : ℝ := max M₀ 0
  have hM0 : 0 ≤ M := le_max_right M₀ 0
  have hM : ∀ z ∈ closedBall z₀ (3 * r), ‖f z‖ ≤ M := fun z hz =>
    (hM₀ z hz).trans (le_max_left M₀ 0)
  have hdecomp : fderiv ℂ f = fun z => ∑ j : Fin n,
      ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) F
        (ContinuousLinearMap.proj j) (fderiv ℂ f z (Pi.single j 1)) :=
    funext fun z => clm_eq_sum_smulRightL _
  rw [hdecomp]
  refine DifferentiableAt.fun_sum fun j _ => ?_
  have hnorm_single : ‖(Pi.single j (1 : ℂ) : Fin n → ℂ)‖ ≤ 1 := by
    simp [Pi.norm_single]
  exact (ContinuousLinearMap.smulRightL ℂ (Fin n → ℂ) F
    (ContinuousLinearMap.proj j)).differentiableAt.comp z₀
      (differentiableAt_fderiv_apply_of_differentiableOn hW hf hr hM0 h3r_sub hM hnorm_single)

/-- A function `f : (Fin n → ℂ) → F` that is complex-differentiable on an open set `W` is
`C^∞` on `W`. -/
theorem contDiffOn_infty_of_differentiableOn {n : ℕ} {F : Type*}
    [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]
    {W : Set (Fin n → ℂ)} (hW : IsOpen W) {f : (Fin n → ℂ) → F}
    (hf : DifferentiableOn ℂ f W) :
    ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) f W := by
  rw [contDiffOn_infty]
  intro k
  induction k generalizing F with
  | zero => exact contDiffOn_zero.mpr hf.continuousOn
  | succ k ih =>
    rw [Nat.cast_add, Nat.cast_one, contDiffOn_succ_iff_fderiv_of_isOpen hW]
    exact ⟨hf, by simp, ih (differentiableOn_fderiv_of_differentiableOn hW hf)⟩

/- ### Cone tangent space and local holomorphic parameterization -/

namespace SmoothProjectiveVariety

variable {N d : ℕ} (X : SmoothProjectiveVariety N d)

/-- The canonical tangent space to the affine cone `X̂` at `z ∈ ℂ^{N+1}`, defined as the
common kernel of the differentials of all homogeneous polynomials vanishing on `X̂`. -/
noncomputable def coneTangentSpace (z : Fin (N + 1) → ℂ) :
    Submodule ℂ (Fin (N + 1) → ℂ) :=
  ⨅ (F : MvPolynomial (Fin (N + 1)) ℂ) (_ : ∃ m, F.IsHomogeneous m)
    (_ : ∀ w ∈ X.cone, MvPolynomial.eval w F = 0),
    LinearMap.ker (fderiv ℂ (fun v => MvPolynomial.eval v F) z).toLinearMap

lemma mem_coneTangentSpace_iff {z v : Fin (N + 1) → ℂ} :
    v ∈ X.coneTangentSpace z ↔
      ∀ (F : MvPolynomial (Fin (N + 1)) ℂ), (∃ m, F.IsHomogeneous m) →
        (∀ w ∈ X.cone, MvPolynomial.eval w F = 0) →
        fderiv ℂ (fun w => MvPolynomial.eval w F) z v = 0 := by
  simp [coneTangentSpace]

/-- The radial vector `z` lies in the cone tangent space `T_z X̂` for every `z ∈ X̂`
(by Euler's homogeneous function theorem). -/
theorem mem_coneTangentSpace_self (z : Fin (N + 1) → ℂ) (hz : z ∈ X.cone) :
    z ∈ X.coneTangentSpace z := by
  rw [mem_coneTangentSpace_iff]
  rintro F ⟨m, hm⟩ hvan
  rw [fderiv_mvPolynomial_eval_self hm z, hvan z hz, mul_zero]

/-- Scaling a cone tangent vector at `z` by `c : ℂ` produces a cone tangent vector at `c • z`. -/
lemma smul_mem_coneTangentSpace (c : ℂ) {z v : Fin (N + 1) → ℂ}
    (hv : v ∈ X.coneTangentSpace z) :
    c • v ∈ X.coneTangentSpace (c • z) := by
  rw [mem_coneTangentSpace_iff] at hv ⊢
  rintro F ⟨m, hm⟩ hvan
  rw [fderiv_mvPolynomial_eval_smul hm c z v, hv F ⟨m, hm⟩ hvan, mul_zero]

/-- A local defining equation tuple `F : Fin k → MvPolynomial (Fin (N + 1)) ℂ` whose
differentials at `z` are linearly independent gives a surjective derivative map
`ℂ^{N+1} →L[ℂ] ℂ^k`. -/
private lemma range_pi_fderiv_eq_top {k : ℕ}
    {F : Fin k → MvPolynomial (Fin (N + 1)) ℂ} {z : Fin (N + 1) → ℂ}
    (hli : LinearIndependent ℂ (fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z)) :
    LinearMap.range
      (ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z).toLinearMap = ⊤ := by
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin k → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z
  by_contra hne
  obtain ⟨K, hK⟩ := Submodule.exists_isCompl (LinearMap.range Φ'.toLinearMap)
  have hKne : K ≠ ⊥ := by
    rintro rfl
    apply hne
    have hsup := hK.sup_eq_top
    rw [sup_bot_eq] at hsup
    exact hsup
  obtain ⟨y, hyK, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hKne
  have hex_coord : ∃ i₀ : Fin k, y i₀ ≠ 0 := by
    by_contra h
    push Not at h
    exact hy0 (funext h)
  obtain ⟨i₀, hi₀⟩ := hex_coord
  let projK : (Fin k → ℂ) →ₗ[ℂ] K := Submodule.projectionOnto K (LinearMap.range Φ'.toLinearMap) hK.symm
  let α : (Fin k → ℂ) →ₗ[ℂ] ℂ := (LinearMap.proj i₀).comp (K.subtype.comp projK)
  have hαker : LinearMap.range Φ'.toLinearMap ≤ LinearMap.ker α := by
    intro w hw
    rw [LinearMap.mem_ker]
    change (projK w : Fin k → ℂ) i₀ = 0
    have h0 : projK w = 0 := Submodule.projectionOnto_apply_right hK.symm ⟨w, hw⟩
    simp [h0]
  have hαne : α ≠ 0 := by
    intro h0
    have hy1 : α y = 0 := by rw [h0]; rfl
    have hy2 : projK y = ⟨y, hyK⟩ := Submodule.projectionOnto_apply_left hK.symm ⟨y, hyK⟩
    have hy3 : α y = y i₀ := by change (projK y : Fin k → ℂ) i₀ = y i₀; rw [hy2]
    exact hi₀ (hy3.symm.trans hy1)
  have hcomb : ∑ j : Fin k, α (Pi.single j 1) • fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z = 0 := by
    ext v
    rw [FunLike.coe_sum, Finset.sum_apply]
    have hΦv : Φ' v = ∑ j : Fin k, (fderiv ℂ (fun w => MvPolynomial.eval w (F j)) z v) •
        Pi.single j (1 : ℂ) := by
      ext i
      simp [Φ', Finset.sum_apply, Pi.single_apply]
    have hzero : α (Φ' v) = 0 := hαker (LinearMap.mem_range_self Φ'.toLinearMap v)
    rw [hΦv, map_sum] at hzero
    simpa [map_smul, mul_comm] using hzero
  have hcoeff := (Fintype.linearIndependent_iff.mp hli) (fun j => α (Pi.single j 1)) hcomb
  apply hαne
  ext j
  simpa using hcoeff j

/-- Local holomorphic parameterization of the affine cone `X̂` near a point `z ∈ X̂` via
Mathlib's implicit function theorem (`ImplicitFunctionData.contDiffAt_implicitFunction`). -/
lemma exists_local_param {z : Fin (N + 1) → ℂ} (hz : z ∈ X.cone)
    {W : Set (Fin (N + 1) → ℂ)} {F : Fin (N - d) → MvPolynomial (Fin (N + 1)) ℂ}
    (hW : IsOpen W) (hzW : z ∈ W)
    (hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0)
    (hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0)
    (hFli : LinearIndependent ℂ (fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z)) :
    let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
      ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z
    ∃ (γ : Φ'.ker → (Fin (N + 1) → ℂ)) (B : Set Φ'.ker),
      IsOpen B ∧ (0 : Φ'.ker) ∈ B ∧
      γ 0 = z ∧
      ContDiffOn ℂ (2 : WithTop ℕ∞) γ B ∧
      HasStrictFDerivAt γ Φ'.ker.subtypeL 0 ∧
      (∀ y ∈ B, γ y ∈ W ∧ γ y ∈ X.cone) := by
  intro Φ'
  let Φ : (Fin (N + 1) → ℂ) → (Fin (N - d) → ℂ) := fun w j => MvPolynomial.eval w (F j)
  have hΦ_cd : ContDiff ℂ (⊤ : WithTop ℕ∞) Φ :=
    contDiff_pi.mpr fun j => mvPolynomial_contDiff_eval (F j)
  have hΦ_deriv : HasStrictFDerivAt Φ Φ' z := by
    refine hasStrictFDerivAt_pi.mpr fun j => ?_
    exact ((mvPolynomial_contDiff_eval (F j)).contDiffAt (x := z)).hasStrictFDerivAt (by simp)
  have hΦ'_surj : LinearMap.range Φ'.toLinearMap = ⊤ := range_pi_fderiv_eq_top hFli
  have hker : Φ'.ker.ClosedComplemented := Φ'.ker_closedComplemented_of_finiteDimensional_range
  let φ : ImplicitFunctionData ℂ (Fin (N + 1) → ℂ) (Fin (N - d) → ℂ) Φ'.ker :=
    { leftFun := Φ
      leftDeriv := Φ'
      rightFun := fun x => Classical.choose hker (x - z)
      rightDeriv := Classical.choose hker
      pt := z
      hasStrictFDerivAt_leftFun := hΦ_deriv
      hasStrictFDerivAt_rightFun :=
        (Classical.choose hker).hasStrictFDerivAt.comp z ((hasStrictFDerivAt_id z).sub_const z)
      range_leftDeriv := hΦ'_surj
      range_rightDeriv := LinearMap.range_eq_of_proj (Classical.choose_spec hker)
      isCompl_ker := LinearMap.isCompl_of_proj (Classical.choose_spec hker) }
  have hΦz : Φ z = 0 := funext fun j => hFvan j z hz
  have hφr : φ.rightFun φ.pt = 0 := by
    change Classical.choose hker (z - z) = 0
    simp
  let γ : Φ'.ker → (Fin (N + 1) → ℂ) := φ.implicitFunction (Φ z)
  have hγ0 : γ 0 = z := by
    simpa [γ, φ, hφr] using φ.implicitFunction_apply_image.self_of_nhds
  have hγ_strict : HasStrictFDerivAt γ Φ'.ker.subtypeL 0 := by
    have h := φ.hasStrictFDerivAt_implicitFunction Φ'.ker.subtypeL
      (ContinuousLinearMap.ext fun x => Classical.choose_spec hker x)
      (ContinuousLinearMap.ext fun x => x.2)
    simpa [γ, φ, hφr] using h
  have hγ_cdAt : ContDiffAt ℂ (2 : WithTop ℕ∞) γ 0 := by
    have hl : ContDiffAt ℂ (2 : WithTop ℕ∞) φ.leftFun φ.pt :=
      (hΦ_cd.of_le (by simp)).contDiffAt
    have hr : ContDiffAt ℂ (2 : WithTop ℕ∞) φ.rightFun φ.pt :=
      ((Classical.choose hker).contDiff.comp (contDiff_id.sub contDiff_const)).contDiffAt
    have hunc : ContDiffAt ℂ (2 : WithTop ℕ∞) φ.implicitFunction.uncurry (φ.prodFun φ.pt) :=
      φ.contDiffAt_implicitFunction hl hr (by simp)
    have hpt : φ.prodFun φ.pt = (Φ z, (0 : Φ'.ker)) := by
      simp [ImplicitFunctionData.prodFun_apply, φ]
    rw [hpt] at hunc
    have hin : ContDiffAt ℂ (2 : WithTop ℕ∞) (fun y : Φ'.ker => (Φ z, y)) 0 :=
      (contDiffAt_const.prodMk contDiffAt_id)
    exact hunc.comp 0 hin
  have hev_cd : ∀ᶠ y in 𝓝 (0 : Φ'.ker), ContDiffAt ℂ (2 : WithTop ℕ∞) γ y :=
    hγ_cdAt.eventually (by simp)
  have hev_W : ∀ᶠ y in 𝓝 (0 : Φ'.ker), γ y ∈ W := by
    have hcont : ContinuousAt γ 0 := hγ_strict.continuousAt
    rw [← hγ0] at hzW
    exact hcont.eventually (hW.mem_nhds hzW)
  have hev_eq : ∀ᶠ y in 𝓝 (0 : Φ'.ker), Φ (γ y) = 0 := by
    have hmap := φ.leftFun_implicitFunction
    have hpt : φ.prodFun φ.pt = (Φ z, (0 : Φ'.ker)) := by
      simp [ImplicitFunctionData.prodFun_apply, φ]
    rw [hpt] at hmap
    have hcont_in : Tendsto (fun y : Φ'.ker => (Φ z, y)) (𝓝 0) (𝓝 (Φ z, 0)) :=
      tendsto_const_nhds.prodMk_nhds tendsto_id
    filter_upwards [hcont_in.eventually hmap] with y hy
    exact hy.trans hΦz
  have hev_all : ∀ᶠ y in 𝓝 (0 : Φ'.ker),
      ContDiffAt ℂ (2 : WithTop ℕ∞) γ y ∧ γ y ∈ W ∧ Φ (γ y) = 0 :=
    hev_cd.and (hev_W.and hev_eq)
  obtain ⟨B, hBsub, hBopen, h0B⟩ := _root_.eventually_nhds_iff.mp hev_all
  refine ⟨γ, B, hBopen, h0B, hγ0, ?_, hγ_strict, ?_⟩
  · intro y hy
    exact (hBsub y hy).1.contDiffWithinAt
  · intro y hy
    have ⟨_, hyW, hyΦ⟩ := hBsub y hy
    exact ⟨hyW, (hFiff (γ y) hyW).mpr fun j => congrFun hyΦ j⟩

/-- On a local holomorphic parameterization `γ : B → X̂`, the tangent vectors `Dγ(y)(u)` lie in
the cone tangent space `T_{γ(y)} X̂` for every `y ∈ B`. -/
lemma fderiv_mem_coneTangentSpace_of_mapsTo_cone {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E]
    {γ : E → Fin (N + 1) → ℂ} {B : Set E} (hB : IsOpen B)
    (hγ_diff : DifferentiableOn ℂ γ B) (hγ_cone : ∀ y ∈ B, γ y ∈ X.cone)
    {y : E} (hy : y ∈ B) (u : E) :
    fderiv ℂ γ y u ∈ X.coneTangentSpace (γ y) := by
  rw [mem_coneTangentSpace_iff]
  rintro G _ hGvan
  have hcomp_zero : (fun t => MvPolynomial.eval (γ t) G) =ᶠ[𝓝 y] fun _ => (0 : ℂ) :=
    Filter.eventually_of_mem (hB.mem_nhds hy) fun t ht => hGvan (γ t) (hγ_cone t ht)
  have hf1 : HasFDerivAt (fun t => MvPolynomial.eval (γ t) G)
      ((fderiv ℂ (fun w => MvPolynomial.eval w G) (γ y)).comp (fderiv ℂ γ y)) y :=
    ((mvPolynomial_differentiable_eval G) (γ y)).hasFDerivAt.comp y
      (hγ_diff.differentiableAt (hB.mem_nhds hy)).hasFDerivAt
  have hf2 : HasFDerivAt (fun t => MvPolynomial.eval (γ t) G) 0 y :=
    (hasFDerivAt_const (𝕜 := ℂ) (0 : ℂ) y).congr_of_eventuallyEq hcomp_zero
  have heq := hf1.unique hf2
  exact congrArg (fun L : E →L[ℂ] ℂ => L u) heq

/-- At any `z ∈ X̂`, the canonical cone tangent space equals the joint kernel of the differentials
of any local smooth defining equations `F`. -/
theorem coneTangentSpace_eq_local {z : Fin (N + 1) → ℂ} (hz : z ∈ X.cone)
    {W : Set (Fin (N + 1) → ℂ)} {F : Fin (N - d) → MvPolynomial (Fin (N + 1)) ℂ}
    (hW : IsOpen W) (hzW : z ∈ W)
    (hFhom : ∀ j, ∃ m, (F j).IsHomogeneous m)
    (hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0)
    (hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0)
    (hFli : LinearIndependent ℂ (fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z)) :
    X.coneTangentSpace z =
      ⨅ j : Fin (N - d), LinearMap.ker (fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z).toLinearMap := by
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z
  have hker_eq : LinearMap.ker Φ'.toLinearMap =
      ⨅ j : Fin (N - d), LinearMap.ker (fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z).toLinearMap := by
    ext v
    simp [Φ', funext_iff]
  rw [← hker_eq]
  apply le_antisymm
  · intro v hv
    rw [hker_eq, Submodule.mem_iInf]
    intro j
    exact (mem_coneTangentSpace_iff X).mp hv (F j) (hFhom j) (hFvan j)
  · obtain ⟨γ, B, hBopen, h0B, hγ0, hγcd, hγstrict, hγmaps⟩ :=
      X.exists_local_param hz hW hzW hFvan hFiff hFli
    intro v hv
    have hdiff : DifferentiableOn ℂ γ B := hγcd.differentiableOn (by simp)
    have hmem := X.fderiv_mem_coneTangentSpace_of_mapsTo_cone hBopen hdiff
      (fun y hy => (hγmaps y hy).2) h0B ⟨v, hv⟩
    rw [hγ0, hγstrict.hasFDerivAt.fderiv] at hmem
    exact hmem

/-- The cone tangent space `T_z X̂` has complex dimension `d + 1` at every point `z ∈ X̂`. -/
theorem finrank_coneTangentSpace (z : Fin (N + 1) → ℂ) (hz : z ∈ X.cone) :
    Module.finrank ℂ (X.coneTangentSpace z) = d + 1 := by
  obtain ⟨W, F, hW, hzW, _, hFhom, hFvan_mk, hFiff_mk, hFli⟩ := X.isSmooth z hz.1 hz.2
  have hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0 :=
    fun j w ⟨hw, hwx⟩ => hFvan_mk j w hw hwx
  have hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0 := hFiff_mk
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z
  have hker_eq : X.coneTangentSpace z = LinearMap.ker Φ'.toLinearMap := by
    rw [X.coneTangentSpace_eq_local hz hW hzW hFhom hFvan hFiff hFli]
    ext v
    simp [Φ', funext_iff]
  rw [hker_eq]
  have hrk := LinearMap.finrank_range_add_finrank_ker Φ'.toLinearMap
  have hsurj : LinearMap.range Φ'.toLinearMap = ⊤ := range_pi_fderiv_eq_top hFli
  rw [hsurj, finrank_top] at hrk
  simp only [Module.finrank_fin_fun] at hrk
  have hd : d ≤ N := X.dim_le
  omega

end SmoothProjectiveVariety

/- ### Holomorphic `p`-forms and the sheaf `holFormSheaf` -/

/-- A holomorphic `p`-form on an open subset `U ⊆ X`, represented as a basic (`ℂˣ`-invariant,
horizontal) locally-holomorphic alternating `p`-form on the affine cone `X.coneOfOpen U`. -/
structure HolForm {N d : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat) (p : ℕ) where
  toFun : ∀ z ∈ X.coneOfOpen U, AlternatingMap ℂ (X.coneTangentSpace z) ℂ (Fin p)
  horizontal : ∀ z (hz : z ∈ X.coneOfOpen U) (v : Fin p → X.coneTangentSpace z),
    (∃ i, (v i : Fin (N + 1) → ℂ) = z) → toFun z hz v = 0
  invariant : ∀ (c : ℂ) (hc : c ≠ 0) z (hz : z ∈ X.coneOfOpen U)
    (v : Fin p → X.coneTangentSpace z),
    toFun (c • z) (X.smul_mem_coneOfOpen hc hz)
      (fun i => ⟨c • (v i : Fin (N + 1) → ℂ), X.smul_mem_coneTangentSpace c (v i).2⟩) =
      toFun z hz v
  locallyHolomorphic : ∀ z₀ ∈ X.coneOfOpen U,
    ∃ (W : Set (Fin (N + 1) → ℂ))
      (η : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ),
      IsOpen W ∧ z₀ ∈ W ∧ DifferentiableOn ℂ η W ∧
      ∀ z (hzU : z ∈ X.coneOfOpen U), z ∈ W → ∀ v : Fin p → X.coneTangentSpace z,
        toFun z hzU v = η z (fun i => (v i : Fin (N + 1) → ℂ))

namespace HolForm

noncomputable section

variable {N d : ℕ} {X : SmoothProjectiveVariety N d} {U V : Opens X.topCat} {p : ℕ}

@[ext]
theorem ext {ω₁ ω₂ : HolForm X U p}
    (h : ∀ z (hz : z ∈ X.coneOfOpen U) (v : Fin p → X.coneTangentSpace z),
      ω₁.toFun z hz v = ω₂.toFun z hz v) : ω₁ = ω₂ := by
  cases ω₁
  cases ω₂
  congr
  funext z hz
  ext v
  exact h z hz v

instance : Zero (HolForm X U p) where
  zero :=
    { toFun := fun _ _ => 0
      horizontal := fun _ _ _ _ => rfl
      invariant := fun _ _ _ _ _ => rfl
      locallyHolomorphic := fun _ _ =>
        ⟨Set.univ, 0, isOpen_univ, trivial, differentiableOn_const 0, fun _ _ _ _ => rfl⟩ }

instance : Add (HolForm X U p) where
  add ω₁ ω₂ :=
    { toFun := fun z hz => ω₁.toFun z hz + ω₂.toFun z hz
      horizontal := fun z hz v hv => by
        simp [ω₁.horizontal z hz v hv, ω₂.horizontal z hz v hv]
      invariant := fun c hc z hz v => by
        simp [ω₁.invariant c hc z hz v, ω₂.invariant c hc z hz v]
      locallyHolomorphic := fun z₀ hz₀ => by
        obtain ⟨W₁, η₁, hW₁, hz₁, hd₁, heq₁⟩ := ω₁.locallyHolomorphic z₀ hz₀
        obtain ⟨W₂, η₂, hW₂, hz₂, hd₂, heq₂⟩ := ω₂.locallyHolomorphic z₀ hz₀
        exact ⟨W₁ ∩ W₂, fun z => η₁ z + η₂ z, hW₁.inter hW₂, ⟨hz₁, hz₂⟩,
          (hd₁.mono inter_subset_left).add (hd₂.mono inter_subset_right),
          fun z hzU ⟨hzW₁, hzW₂⟩ v => by
            simp [heq₁ z hzU hzW₁ v, heq₂ z hzU hzW₂ v]⟩ }

instance : Neg (HolForm X U p) where
  neg ω :=
    { toFun := fun z hz => -ω.toFun z hz
      horizontal := fun z hz v hv => by simp [ω.horizontal z hz v hv]
      invariant := fun c hc z hz v => by simp [ω.invariant c hc z hz v]
      locallyHolomorphic := fun z₀ hz₀ => by
        obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z₀ hz₀
        exact ⟨W, fun z => -η z, hW, hzW, hd.neg,
          fun z hzU hzw v => by simp [heq z hzU hzw v]⟩ }

instance : Sub (HolForm X U p) where
  sub ω₁ ω₂ := ω₁ + (-ω₂)

instance : SMul ℂ (HolForm X U p) where
  smul c ω :=
    { toFun := fun z hz => c • ω.toFun z hz
      horizontal := fun z hz v hv => by simp [ω.horizontal z hz v hv]
      invariant := fun a ha z hz v => by simp [ω.invariant a ha z hz v]
      locallyHolomorphic := fun z₀ hz₀ => by
        obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z₀ hz₀
        exact ⟨W, fun z => c • η z, hW, hzW, hd.const_smul c,
          fun z hzU hzw v => by simp [heq z hzU hzw v]⟩ }

@[simp] lemma zero_toFun (z : Fin (N + 1) → ℂ) (hz : z ∈ X.coneOfOpen U) :
    (0 : HolForm X U p).toFun z hz = 0 := rfl

@[simp] lemma add_toFun (ω₁ ω₂ : HolForm X U p) (z : Fin (N + 1) → ℂ) (hz : z ∈ X.coneOfOpen U) :
    (ω₁ + ω₂).toFun z hz = ω₁.toFun z hz + ω₂.toFun z hz := rfl

@[simp] lemma neg_toFun (ω : HolForm X U p) (z : Fin (N + 1) → ℂ) (hz : z ∈ X.coneOfOpen U) :
    (-ω).toFun z hz = -ω.toFun z hz := rfl

@[simp] lemma smul_toFun (c : ℂ) (ω : HolForm X U p) (z : Fin (N + 1) → ℂ)
    (hz : z ∈ X.coneOfOpen U) :
    (c • ω).toFun z hz = c • ω.toFun z hz := rfl

instance : AddCommGroup (HolForm X U p) where
  add_assoc a b c := by ext z hz v; simp [add_assoc]
  zero_add a := by ext z hz v; simp
  add_zero a := by ext z hz v; simp
  add_comm a b := by ext z hz v; simp [add_comm]
  neg_add_cancel a := by ext z hz v; simp
  sub_eq_add_neg _ _ := rfl
  nsmul := nsmulRec
  zsmul := zsmulRec

instance : Module ℂ (HolForm X U p) where
  one_smul a := by ext z hz v; simp
  mul_smul c₁ c₂ a := by ext z hz v; simp [mul_smul]
  smul_zero c := by ext z hz v; simp
  smul_add c a b := by ext z hz v; simp [smul_add]
  add_smul c₁ c₂ a := by ext z hz v; simp [add_smul]
  zero_smul a := by ext z hz v; simp

/-- Restriction of a holomorphic `p`-form from `V` to `U ≤ V`. -/
def restrict (h : U ≤ V) (ω : HolForm X V p) : HolForm X U p where
  toFun z hz := ω.toFun z (X.coneOfOpen_mono h hz)
  horizontal z hz v hv := ω.horizontal z (X.coneOfOpen_mono h hz) v hv
  invariant c hc z hz v := ω.invariant c hc z (X.coneOfOpen_mono h hz) v
  locallyHolomorphic z₀ hz₀ := by
    obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z₀ (X.coneOfOpen_mono h hz₀)
    exact ⟨W, η, hW, hzW, hd, fun z hzU hzw v => heq z (X.coneOfOpen_mono h hzU) hzw v⟩

@[simp]
lemma restrict_toFun (h : U ≤ V) (ω : HolForm X V p) (z : Fin (N + 1) → ℂ)
    (hz : z ∈ X.coneOfOpen U) :
    (ω.restrict h).toFun z hz = ω.toFun z (X.coneOfOpen_mono h hz) := rfl

/-- Restriction of holomorphic `p`-forms as an additive group homomorphism. -/
def restrictAddHom (h : U ≤ V) : HolForm X V p →+ HolForm X U p where
  toFun := restrict h
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Scalar multiplication by `c : ℂ` as an additive group endomorphism of `HolForm X U p`. -/
def smulAddHom (c : ℂ) : HolForm X U p →+ HolForm X U p where
  toFun := (c • ·)
  map_zero' := smul_zero c
  map_add' := smul_add c

end

end HolForm

/-- Every holomorphic `p`-form on an open subset of a `d`-dimensional smooth projective variety
vanishes when `p > d`. -/
theorem holForm_subsingleton_of_gt {N d : ℕ} (X : SmoothProjectiveVariety N d)
    {p : ℕ} (hp : p > d) (U : Opens X.topCat) :
    Subsingleton (HolForm X U p) := by
  refine subsingleton_iff.mpr fun ω₁ ω₂ => ?_
  have hzero : ∀ ω : HolForm X U p, ω = 0 := by
    intro ω
    ext z hz v
    simp only [HolForm.zero_toFun, AlternatingMap.zero_apply]
    let T := X.coneTangentSpace z
    let zT : T := ⟨z, X.mem_coneTangentSpace_self z (X.coneOfOpen_subset_cone U hz)⟩
    let L : Submodule ℂ T := Submodule.span ℂ {zT}
    let Q := T ⧸ L
    have hzT_ne : zT ≠ 0 := fun h => X.ne_zero_of_mem_coneOfOpen hz (congrArg Subtype.val h)
    have hfinL : Module.finrank ℂ L = 1 := finrank_span_singleton hzT_ne
    have hfinT : Module.finrank ℂ T = d + 1 :=
      X.finrank_coneTangentSpace z (X.coneOfOpen_subset_cone U hz)
    have hfinQ : Module.finrank ℂ (T ⧸ L) = d := by
      have hadd := Submodule.finrank_quotient_add_finrank L
      omega
    have hnotli : ¬ LinearIndependent ℂ (fun i : Fin p => L.mkQ (v i)) := by
      intro hli
      have hle := hli.fintype_card_le_finrank
      rw [Fintype.card_fin, hfinQ] at hle
      omega
    rw [Fintype.not_linearIndependent_iff] at hnotli
    obtain ⟨a, hsumQ, i₀, ha0⟩ := hnotli
    have hsum_mem : ∑ i : Fin p, a i • v i ∈ L := by
      rw [← Submodule.Quotient.mk_eq_zero]
      change L.mkQ (∑ i : Fin p, a i • v i) = 0
      simpa [map_sum, map_smul] using hsumQ
    rw [Submodule.mem_span_singleton] at hsum_mem
    obtain ⟨c, hc⟩ := hsum_mem
    have hvi0 : v i₀ = (a i₀)⁻¹ • (c • zT - ∑ i ∈ Finset.univ.erase i₀, a i • v i) := by
      have hsplit := Finset.add_sum_erase Finset.univ (fun i => a i • v i) (Finset.mem_univ i₀)
      rw [← hc] at hsplit
      have hsub : a i₀ • v i₀ = c • zT - ∑ i ∈ Finset.univ.erase i₀, a i • v i :=
        eq_sub_of_add_eq hsplit
      rw [← hsub, inv_smul_smul₀ ha0]
    have hupd : v = Function.update v i₀
        ((a i₀)⁻¹ • (c • zT - ∑ i ∈ Finset.univ.erase i₀, a i • v i)) := by
      rw [← hvi0, Function.update_eq_self]
    rw [hupd, (ω.toFun z hz).map_update_smul, (ω.toFun z hz).map_update_sub]
    have hterm1 : ω.toFun z hz (Function.update v i₀ (c • zT)) = 0 := by
      rw [(ω.toFun z hz).map_update_smul]
      have hhor : ω.toFun z hz (Function.update v i₀ zT) = 0 :=
        ω.horizontal z hz _ ⟨i₀, by simp [zT]⟩
      simp [hhor]
    have hterm2 : ω.toFun z hz
        (Function.update v i₀ (∑ i ∈ Finset.univ.erase i₀, a i • v i)) = 0 := by
      rw [(ω.toFun z hz).map_update_sum]
      refine Finset.sum_eq_zero fun i hi => ?_
      rw [(ω.toFun z hz).map_update_smul]
      have hine : i ≠ i₀ := (Finset.mem_erase.mp hi).1
      have heq : ω.toFun z hz (Function.update v i₀ (v i)) = 0 :=
        (ω.toFun z hz).map_eq_zero_of_eq _ (by simp [hine]) hine.symm
      simp [heq]
    rw [hterm1, hterm2, sub_zero, smul_zero]
  rw [hzero ω₁, hzero ω₂]

/-- The presheaf of holomorphic `p`-forms on `X`. -/
noncomputable def holFormPresheaf {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    TopCat.Presheaf AddCommGrpCat.{0} X.topCat where
  obj U := AddCommGrpCat.of (HolForm X U.unop p)
  map f := AddCommGrpCat.ofHom (HolForm.restrictAddHom (leOfHom f.unop))
  map_id _ := rfl
  map_comp _ _ := rfl

/-- The presheaf `holFormPresheaf X p` satisfies the sheaf condition directly via unique gluing. -/
theorem isSheaf_holFormPresheaf {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    (holFormPresheaf X p).IsSheaf := by
  rw [TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing]
  intro ι U sf hcompat
  have hex : ∀ z ∈ X.coneOfOpen (iSup U), ∃ i : ι, z ∈ X.coneOfOpen (U i) := by
    intro z hz
    rw [X.coneOfOpen_iSup] at hz
    exact Set.mem_iUnion.mp hz
  have hagree : ∀ (i j : ι) (z : Fin (N + 1) → ℂ)
      (hi : z ∈ X.coneOfOpen (U i)) (hj : z ∈ X.coneOfOpen (U j)),
      (sf i : HolForm X (U i) p).toFun z hi = (sf j : HolForm X (U j) p).toFun z hj := by
    intro i j z hi hj
    have hinf : z ∈ X.coneOfOpen (U i ⊓ U j) := ⟨hi.1, hi.2.1, ⟨hi.2.2, hj.2.2⟩⟩
    have hc := hcompat i j
    have h1 := congrArg (fun ω : HolForm X (U i ⊓ U j) p => ω.toFun z hinf) hc
    exact h1
  let s : HolForm X (iSup U) p :=
    { toFun := fun z hz =>
        let i := (hex z hz).choose
        (sf i : HolForm X (U i) p).toFun z (hex z hz).choose_spec
      horizontal := fun z hz v hv =>
        (sf (hex z hz).choose : HolForm X (U (hex z hz).choose) p).horizontal
          z (hex z hz).choose_spec v hv
      invariant := fun c hc z hz v => by
        let i := (hex z hz).choose
        have hi : z ∈ X.coneOfOpen (U i) := (hex z hz).choose_spec
        have hci : c • z ∈ X.coneOfOpen (U i) := X.smul_mem_coneOfOpen hc hi
        have hcz_eq := hagree (hex (c • z) (X.smul_mem_coneOfOpen hc hz)).choose i (c • z)
          (hex (c • z) (X.smul_mem_coneOfOpen hc hz)).choose_spec hci
        rw [hcz_eq]
        exact (sf i : HolForm X (U i) p).invariant c hc z hi v
      locallyHolomorphic := fun z₀ hz₀ => by
        let i := (hex z₀ hz₀).choose
        have hi : z₀ ∈ X.coneOfOpen (U i) := (hex z₀ hz₀).choose_spec
        obtain ⟨W₁, η, hW₁, hz₁, hd, heq⟩ :=
          (sf i : HolForm X (U i) p).locallyHolomorphic z₀ hi
        obtain ⟨W₂, hW₂, hz₂, _, hW₂_cone⟩ := X.exists_open_nhds_coneOfOpen (U i) hi
        refine ⟨W₁ ∩ W₂, η, hW₁.inter hW₂, ⟨hz₁, hz₂⟩, hd.mono inter_subset_left, ?_⟩
        intro z hzU ⟨hzw₁, hzw₂⟩ v
        have hzi : z ∈ X.coneOfOpen (U i) :=
          hW₂_cone z hzw₂ (X.coneOfOpen_subset_cone (iSup U) hzU)
        have hzeq := hagree (hex z hzU).choose i z (hex z hzU).choose_spec hzi
        rw [hzeq]
        exact heq z hzi hzw₁ v }
  refine ⟨s, ?_, ?_⟩
  · intro i
    apply HolForm.ext
    intro z hz v
    change s.toFun z (X.coneOfOpen_mono (leOfHom (Opens.leSupr U i)) hz) v =
      (sf i : HolForm X (U i) p).toFun z hz v
    have hzeq := hagree (hex z (X.coneOfOpen_mono (leOfHom (Opens.leSupr U i)) hz)).choose i z
      (hex z (X.coneOfOpen_mono (leOfHom (Opens.leSupr U i)) hz)).choose_spec hz
    exact congrArg (fun α => α v) hzeq
  · intro t ht
    apply HolForm.ext
    intro z hz v
    obtain ⟨i, hi⟩ := hex z hz
    have hti := congrArg (fun ω : HolForm X (U i) p => ω.toFun z hi v) (ht i)
    have hsi := hagree (hex z hz).choose i z (hex z hz).choose_spec hi
    change (t : HolForm X (iSup U) p).toFun z hz v =
      (sf (hex z hz).choose : HolForm X (U (hex z hz).choose) p).toFun z
        (hex z hz).choose_spec v
    rw [congrArg (fun α => α v) hsi]
    exact hti

/-- The sheaf of holomorphic `p`-forms `Ω^{p,hol}_{X^an}` on `X`. -/
noncomputable def holFormSheaf {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0} :=
  ⟨holFormPresheaf X p, isSheaf_holFormPresheaf X p⟩

/-- Scalar multiplication by `c : ℂ` on the sheaf of holomorphic `p`-forms. -/
noncomputable def holFormSmul {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) (c : ℂ) :
    holFormSheaf X p ⟶ holFormSheaf X p :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (HolForm.smulAddHom (U := U.unop) c)
     naturality := fun _ _ _ => rfl }⟩

/- ### Exterior derivative `holExtDeriv` -/

/-- An alternating `p`-form vanishing whenever any argument equals `zT` is invariant under adding
arbitrary scalar multiples of `zT` to each argument. -/
private lemma alternatingMap_add_smul_eq {T : Type*} [AddCommGroup T] [Module ℂ T] {p : ℕ}
    (α : AlternatingMap ℂ T ℂ (Fin p)) (zT : T)
    (hhor : ∀ u : Fin p → T, (∃ i, u i = zT) → α u = 0)
    (a : Fin p → ℂ) (u : Fin p → T) :
    α (fun i => a i • zT + u i) = α u := by
  let w : ℕ → Fin p → T := fun k i => if i.val < k then u i else a i • zT + u i
  have hstep : ∀ k : ℕ, k ≤ p → α (w 0) = α (w k) := by
    intro k hk
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [ih (Nat.le_of_succ_le hk)]
      let j : Fin p := ⟨k, hk⟩
      have hwk : w k = Function.update (w (k + 1)) j (a j • zT + u j) := by
        ext i
        by_cases hij : i = j
        · subst hij
          simp [w, j]
        · have hne : i.val ≠ k := fun h => hij (Fin.ext h)
          have hiff : i.val < k ↔ i.val < k + 1 := by omega
          simp [Function.update_of_ne hij, w, hiff]
      have hwk1 : w (k + 1) = Function.update (w (k + 1)) j (u j) := by
        ext i
        by_cases hij : i = j
        · subst hij; simp [w, j]
        · simp [Function.update_of_ne hij]
      rw [hwk, α.map_update_add, α.map_update_smul]
      have hz0 : α (Function.update (w (k + 1)) j zT) = 0 :=
        hhor _ ⟨j, by simp⟩
      rw [hz0, smul_zero, zero_add, ← hwk1]
  have h0 : w 0 = fun i => a i • zT + u i := by
    ext i; simp [w]
  have hp : w p = u := by
    ext i; simp [w, i.isLt]
  rw [← h0, ← hp]
  exact hstep p le_rfl

/-- Well-definedness of the exterior derivative restricted to `X.coneTangentSpace z₀`:
two ambient holomorphic `p`-forms agreeing on `X.coneTangentSpace z` near `z₀` have the same
exterior derivative on `X.coneTangentSpace z₀`. -/
private lemma extDeriv_eq_of_eq_on_cone {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U : Opens X.topCat} {z₀ : Fin (N + 1) → ℂ} (hz₀ : z₀ ∈ X.coneOfOpen U)
    {W₁ W₂ : Set (Fin (N + 1) → ℂ)}
    {η₁ η₂ : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ}
    (hW₁ : IsOpen W₁) (hz₁ : z₀ ∈ W₁) (hd₁ : DifferentiableOn ℂ η₁ W₁)
    (hW₂ : IsOpen W₂) (hz₂ : z₀ ∈ W₂) (hd₂ : DifferentiableOn ℂ η₂ W₂)
    (hagree : ∀ z ∈ X.coneOfOpen U, z ∈ W₁ → z ∈ W₂ →
      ∀ v : Fin p → X.coneTangentSpace z,
        η₁ z (fun i => (v i : Fin (N + 1) → ℂ)) = η₂ z (fun i => (v i : Fin (N + 1) → ℂ)))
    (v : Fin (p + 1) → X.coneTangentSpace z₀) :
    extDeriv η₁ z₀ (fun i => (v i : Fin (N + 1) → ℂ)) =
      extDeriv η₂ z₀ (fun i => (v i : Fin (N + 1) → ℂ)) := by
  obtain ⟨W₀, F, hW₀, hzW₀, _, hFhom, hFvan_mk, hFiff_mk, hFli⟩ := X.isSmooth z₀ hz₀.1 hz₀.2.1
  have hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0 :=
    fun j w ⟨hw, hwx⟩ => hFvan_mk j w hw hwx
  obtain ⟨W_U, hWU, hzWU, _, hWU_cone⟩ := X.exists_open_nhds_coneOfOpen U hz₀
  let W := W₀ ∩ W₁ ∩ W₂ ∩ W_U
  have hW : IsOpen W := ((hW₀.inter hW₁).inter hW₂).inter hWU
  have hzW : z₀ ∈ W := ⟨⟨⟨hzW₀, hz₁⟩, hz₂⟩, hzWU⟩
  have hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0 :=
    fun w hw => hFiff_mk w hw.1.1.1
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => MvPolynomial.eval w (F j)) z₀
  have hT_eq : X.coneTangentSpace z₀ = LinearMap.ker Φ'.toLinearMap := by
    rw [X.coneTangentSpace_eq_local (X.coneOfOpen_subset_cone U hz₀) hW₀ hzW₀ hFhom hFvan
      hFiff_mk hFli]
    ext w
    simp [Φ', funext_iff]
  obtain ⟨γ, B, hBopen, h0B, hγ0, hγcd, hγstrict, hγmaps⟩ :=
    X.exists_local_param (X.coneOfOpen_subset_cone U hz₀) hW hzW hFvan hFiff hFli
  have hγ_diff : DifferentiableOn ℂ γ B := hγcd.differentiableOn (by simp)
  have hγ_cd0 : ContDiffAt ℂ (2 : WithTop ℕ∞) γ 0 := hγcd.contDiffAt (hBopen.mem_nhds h0B)
  -- Pullbacks `γ* η₁` and `γ* η₂` agree on `B ∈ 𝓝 0`
  have hpull_eq :
      (fun y => (η₁ (γ y)).compContinuousLinearMap (fderiv ℂ γ y)) =ᶠ[𝓝 (0 : Φ'.ker)]
      (fun y => (η₂ (γ y)).compContinuousLinearMap (fderiv ℂ γ y)) := by
    refine Filter.eventually_of_mem (hBopen.mem_nhds h0B) fun y hy => ?_
    ext u
    have hyW : γ y ∈ W := (hγmaps y hy).1
    have hyC : γ y ∈ X.cone := (hγmaps y hy).2
    have hyU : γ y ∈ X.coneOfOpen U := hWU_cone (γ y) hyW.2 hyC
    have hu_mem : ∀ i : Fin p, fderiv ℂ γ y (u i) ∈ X.coneTangentSpace (γ y) :=
      fun i => X.fderiv_mem_coneTangentSpace_of_mapsTo_cone hBopen hγ_diff
        (fun t ht => (hγmaps t ht).2) hy (u i)
    exact hagree (γ y) hyU hyW.1.1.2 hyW.1.2 (fun i => ⟨fderiv ℂ γ y (u i), hu_mem i⟩)
  have hext_eq := hpull_eq.extDeriv_eq
  have hpb1 := extDeriv_pullback (ω := η₁) (f := γ) (r := (2 : WithTop ℕ∞))
    (by rw [hγ0]; exact hd₁.differentiableAt (hW₁.mem_nhds hz₁)) hγ_cd0 (by simp)
  have hpb2 := extDeriv_pullback (ω := η₂) (f := γ) (r := (2 : WithTop ℕ∞))
    (by rw [hγ0]; exact hd₂.differentiableAt (hW₂.mem_nhds hz₂)) hγ_cd0 (by simp)
  rw [hpb1, hpb2, hγ0, hγstrict.hasFDerivAt.fderiv] at hext_eq
  let u : Fin (p + 1) → Φ'.ker := fun i => ⟨(v i : Fin (N + 1) → ℂ), hT_eq ▸ (v i).2⟩
  exact congrArg (fun α : Φ'.ker [⋀^Fin (p + 1)]→L[ℂ] ℂ => α u) hext_eq

/-- Preservation of horizontality under `extDeriv` for any local ambient holomorphic extension
of a holomorphic `p`-form `ω`, via the scaling pullback `Ψ(t, y) = t • γ(y)`. -/
private lemma extDeriv_horizontal_of_basic {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U : Opens X.topCat} (ω : HolForm X U p)
    {z₀ : Fin (N + 1) → ℂ} (hz₀ : z₀ ∈ X.coneOfOpen U)
    {W₁ : Set (Fin (N + 1) → ℂ)}
    {η : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ}
    (hW₁ : IsOpen W₁) (hz₁ : z₀ ∈ W₁) (hd₁ : DifferentiableOn ℂ η W₁)
    (heq₁ : ∀ z (hzU : z ∈ X.coneOfOpen U), z ∈ W₁ → ∀ v : Fin p → X.coneTangentSpace z,
      ω.toFun z hzU v = η z (fun i => (v i : Fin (N + 1) → ℂ)))
    (v : Fin (p + 1) → X.coneTangentSpace z₀)
    (hv : ∃ i, (v i : Fin (N + 1) → ℂ) = z₀) :
    extDeriv η z₀ (fun k => (v k : Fin (N + 1) → ℂ)) = 0 := by
  obtain ⟨i₀, hi₀⟩ := hv
  obtain ⟨W₀, F, hW₀, hzW₀, _, hFhom, hFvan_mk, hFiff_mk, hFli⟩ := X.isSmooth z₀ hz₀.1 hz₀.2.1
  have hFvan : ∀ j, ∀ w ∈ X.cone, MvPolynomial.eval w (F j) = 0 :=
    fun j w ⟨hw, hwx⟩ => hFvan_mk j w hw hwx
  obtain ⟨W_U, hWU, hzWU, _, hWU_cone⟩ := X.exists_open_nhds_coneOfOpen U hz₀
  let W := W₀ ∩ W₁ ∩ W_U
  have hW : IsOpen W := (hW₀.inter hW₁).inter hWU
  have hzW : z₀ ∈ W := ⟨⟨hzW₀, hz₁⟩, hzWU⟩
  have hFiff : ∀ w ∈ W, w ∈ X.cone ↔ ∀ j, MvPolynomial.eval w (F j) = 0 :=
    fun w hw => hFiff_mk w hw.1.1
  let Φ' : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N - d) → ℂ) :=
    ContinuousLinearMap.pi fun j => fderiv ℂ (fun w => MvPolynomial.eval w (F j)) z₀
  have hT_eq : X.coneTangentSpace z₀ = LinearMap.ker Φ'.toLinearMap := by
    rw [X.coneTangentSpace_eq_local (X.coneOfOpen_subset_cone U hz₀) hW₀ hzW₀ hFhom hFvan
      hFiff_mk hFli]
    ext w
    simp [Φ', funext_iff]
  obtain ⟨γ, B, hBopen, h0B, hγ0, hγcd, hγstrict, hγmaps⟩ :=
    X.exists_local_param (X.coneOfOpen_subset_cone U hz₀) hW hzW hFvan hFiff hFli
  have hγ_diff : DifferentiableOn ℂ γ B := hγcd.differentiableOn (by simp)
  have hγ_cd0 : ContDiffAt ℂ (2 : WithTop ℕ∞) γ 0 := hγcd.contDiffAt (hBopen.mem_nhds h0B)
  -- Scaling map `Ψ(t, y) = t • γ(y)`
  let Ψ : ℂ × Φ'.ker → (Fin (N + 1) → ℂ) := fun q => q.1 • γ q.2
  have hΨ_pt : Ψ (1, 0) = z₀ := by simp [Ψ, hγ0]
  have hΨ_cd : ContDiffAt ℂ (2 : WithTop ℕ∞) Ψ (1, 0) :=
    contDiffAt_fst.smul (hγ_cd0.comp (1, (0 : Φ'.ker)) contDiffAt_snd)
  have hΨ_fderiv : ∀ (t : ℂ) {y : Φ'.ker} (_ : y ∈ B) (a : ℂ) (u : Φ'.ker),
      fderiv ℂ Ψ (t, y) (a, u) = t • fderiv ℂ γ y u + a • γ y := by
    intro t y hy a u
    have h1 : HasFDerivAt (fun q : ℂ × Φ'.ker => q.1) (ContinuousLinearMap.fst ℂ ℂ Φ'.ker) (t, y) :=
      hasFDerivAt_fst
    have h2 : HasFDerivAt (fun q : ℂ × Φ'.ker => γ q.2)
        ((fderiv ℂ γ y).comp (ContinuousLinearMap.snd ℂ ℂ Φ'.ker)) (t, y) :=
      (hγ_diff.differentiableAt (hBopen.mem_nhds hy)).hasFDerivAt.comp (t, y) hasFDerivAt_snd
    have hsmul : HasFDerivAt Ψ
        (t • ((fderiv ℂ γ y).comp (ContinuousLinearMap.snd ℂ ℂ Φ'.ker)) +
          (ContinuousLinearMap.fst ℂ ℂ Φ'.ker).smulRight (γ y)) (t, y) := h1.smul h2
    rw [hsmul.fderiv]
    rfl
  -- Projection `π₂` and pulled-back form `θ = γ* η`
  let π₂ : (ℂ × Φ'.ker) →L[ℂ] Φ'.ker := ContinuousLinearMap.snd ℂ ℂ Φ'.ker
  let θ : Φ'.ker → Φ'.ker [⋀^Fin p]→L[ℂ] ℂ :=
    fun y => (η (γ y)).compContinuousLinearMap (fderiv ℂ γ y)
  have hθ_diff : DifferentiableAt ℂ θ 0 := by
    have h1 : DifferentiableAt ℂ (fun y => η (γ y)) 0 :=
      (hd₁.differentiableAt (hW₁.mem_nhds (hγ0.symm ▸ hz₁))).comp 0 hγstrict.differentiableAt
    have h2 : DifferentiableAt ℂ (fderiv ℂ γ) 0 :=
      (hγ_cd0.fderiv_right (m := (1 : WithTop ℕ∞)) (by norm_num)).differentiableAt (by simp)
    exact h1.continuousAlternatingMapCompContinuousLinearMap h2
  -- Show `Ψ* η =ᶠ[𝓝 (1, 0)] π₂* θ`
  have hpull_eq :
      (fun q : ℂ × Φ'.ker => (η (Ψ q)).compContinuousLinearMap (fderiv ℂ Ψ q)) =ᶠ[𝓝 (1, 0)]
      (fun q : ℂ × Φ'.ker => (θ (π₂ q)).compContinuousLinearMap (fderiv ℂ π₂ q)) := by
    have hev_ne : ∀ᶠ q : ℂ × Φ'.ker in 𝓝 (1, 0), q.1 ≠ 0 :=
      (continuousAt_fst (p := ((1 : ℂ), (0 : Φ'.ker)))).eventually
        ((isOpen_ne (x := (0 : ℂ))).mem_nhds (one_ne_zero : (1 : ℂ) ≠ 0))
    have hev_B : ∀ᶠ q : ℂ × Φ'.ker in 𝓝 (1, 0), q.2 ∈ B :=
      continuousAt_snd.eventually (hBopen.mem_nhds h0B)
    have hev_W1 : ∀ᶠ q : ℂ × Φ'.ker in 𝓝 (1, 0), Ψ q ∈ W₁ :=
      hΨ_cd.continuousAt.eventually (hW₁.mem_nhds (hΨ_pt.symm ▸ hz₁))
    filter_upwards [hev_ne, hev_B, hev_W1] with q hq_ne hqB hqW1
    rcases q with ⟨t, y⟩
    dsimp only at hq_ne hqB hqW1
    have hyW : γ y ∈ W := (hγmaps y hqB).1
    have hyC : γ y ∈ X.cone := (hγmaps y hqB).2
    have hyU : γ y ∈ X.coneOfOpen U := hWU_cone (γ y) hyW.2 hyC
    have htyU : t • γ y ∈ X.coneOfOpen U := X.smul_mem_coneOfOpen hq_ne hyU
    have htyC : t • γ y ∈ X.cone := X.coneOfOpen_subset_cone U htyU
    ext w
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv]
    change η (t • γ y) (fun k => fderiv ℂ Ψ (t, y) (w k)) =
      η (γ y) (fun k => fderiv ℂ γ y (w k).2)
    have hu_mem : ∀ k : Fin p, fderiv ℂ γ y (w k).2 ∈ X.coneTangentSpace (γ y) :=
      fun k => X.fderiv_mem_coneTangentSpace_of_mapsTo_cone hBopen hγ_diff
        (fun s hs => (hγmaps s hs).2) hqB (w k).2
    have harg_eq : (fun k : Fin p => fderiv ℂ Ψ (t, y) (w k)) =
        fun k : Fin p =>
          (((w k).1 * t⁻¹) • (t • γ y) + t • fderiv ℂ γ y (w k).2) := by
      ext k j
      rw [show fderiv ℂ Ψ (t, y) (w k) = t • fderiv ℂ γ y (w k).2 + (w k).1 • γ y from
        hΨ_fderiv t hqB (w k).1 (w k).2]
      rw [smul_smul, mul_assoc, inv_mul_cancel₀ hq_ne, mul_one, add_comm]
    rw [harg_eq]
    let zT : X.coneTangentSpace (t • γ y) := ⟨t • γ y, X.mem_coneTangentSpace_self (t • γ y) htyC⟩
    let uT : Fin p → X.coneTangentSpace (t • γ y) :=
      fun k => ⟨t • fderiv ℂ γ y (w k).2, X.smul_mem_coneTangentSpace t (hu_mem k)⟩
    have h1 := heq₁ (t • γ y) htyU hqW1 (fun k => ((w k).1 * t⁻¹) • zT + uT k)
    have h2 := heq₁ (γ y) hyU hyW.1.2 (fun k => ⟨fderiv ℂ γ y (w k).2, hu_mem k⟩)
    change η (t • γ y) (fun k => (((w k).1 * t⁻¹) • zT + uT k : X.coneTangentSpace (t • γ y))) =
      η (γ y) (fun k => (⟨fderiv ℂ γ y (w k).2, hu_mem k⟩ : X.coneTangentSpace (γ y)))
    rw [← h1, ← h2]
    rw [alternatingMap_add_smul_eq (ω.toFun (t • γ y) htyU) zT
      (fun u hu => ω.horizontal (t • γ y) htyU u
        (by obtain ⟨j, hj⟩ := hu; exact ⟨j, congrArg Subtype.val hj⟩))]
    exact ω.invariant t hq_ne (γ y) hyU (fun k => ⟨fderiv ℂ γ y (w k).2, hu_mem k⟩)
  have hext_eq := hpull_eq.extDeriv_eq
  have hpbΨ := extDeriv_pullback (ω := η) (f := Ψ) (x := ((1 : ℂ), (0 : Φ'.ker)))
    (r := (2 : WithTop ℕ∞))
    (by rw [hΨ_pt]; exact hd₁.differentiableAt (hW₁.mem_nhds hz₁)) hΨ_cd (by simp)
  have hpbπ := extDeriv_pullback (ω := θ) (f := π₂) (x := ((1 : ℂ), (0 : Φ'.ker)))
    (r := (2 : WithTop ℕ∞))
    (by simpa [π₂] using hθ_diff) π₂.contDiff.contDiffAt (by simp)
  rw [hpbΨ, hpbπ, hΨ_pt] at hext_eq
  -- Evaluate at `w k = if k = i₀ then (1, 0) else (0, v k)`
  let w : Fin (p + 1) → ℂ × Φ'.ker :=
    fun k => if k = i₀ then (1, 0) else (0, ⟨(v k : Fin (N + 1) → ℂ), hT_eq ▸ (v k).2⟩)
  have happ := congrArg (fun α : (ℂ × Φ'.ker) [⋀^Fin (p + 1)]→L[ℂ] ℂ => α w) hext_eq
  have hlhs : (fun k => fderiv ℂ Ψ (1, 0) (w k)) = fun k => (v k : Fin (N + 1) → ℂ) := by
    ext k j
    by_cases hk : k = i₀
    · subst hk
      have h1 := hΨ_fderiv 1 h0B 1 0
      simp only [w, ↓reduceIte, h1, map_zero, smul_zero, zero_add, one_smul, hγ0, hi₀]
    · have h1 := hΨ_fderiv 1 h0B 0 ⟨(v k : Fin (N + 1) → ℂ), hT_eq ▸ (v k).2⟩
      simp only [w, hk, ↓reduceIte, h1, zero_smul, add_zero, one_smul,
        hγstrict.hasFDerivAt.fderiv, Submodule.coe_subtypeL, Submodule.coe_subtype]
  have hrhs : ((extDeriv θ (π₂ (1, 0))).compContinuousLinearMap (fderiv ℂ π₂ (1, 0))) w = 0 := by
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, ContinuousLinearMap.fderiv]
    exact (extDeriv θ (π₂ (1, 0))).map_coord_zero i₀ (by simp [w, π₂])
  simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def, hlhs] at happ
  exact happ.trans hrhs

/-- Exterior derivative of a holomorphic `p`-form on an open subset `U ⊆ X`. -/
noncomputable def holExtDerivSection {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (p : ℕ) (ω : HolForm X U p) : HolForm X U (p + 1) where
  toFun z hz :=
    let η := (ω.locallyHolomorphic z hz).choose_spec.choose
    (extDeriv η z).toAlternatingMap.compLinearMap (X.coneTangentSpace z).subtype
  horizontal z hz v hv := by
    let hspec := (ω.locallyHolomorphic z hz).choose_spec.choose_spec
    exact extDeriv_horizontal_of_basic X ω hz hspec.1 hspec.2.1 hspec.2.2.1 hspec.2.2.2 v hv
  invariant c hc z hz v := by
    let W₂ := (ω.locallyHolomorphic (c • z) (X.smul_mem_coneOfOpen hc hz)).choose
    let η₂ := (ω.locallyHolomorphic (c • z) (X.smul_mem_coneOfOpen hc hz)).choose_spec.choose
    have hspec₂ :=
      (ω.locallyHolomorphic (c • z) (X.smul_mem_coneOfOpen hc hz)).choose_spec.choose_spec
    let W₁ := (ω.locallyHolomorphic z hz).choose
    let η₁ := (ω.locallyHolomorphic z hz).choose_spec.choose
    have hspec₁ := (ω.locallyHolomorphic z hz).choose_spec.choose_spec
    -- Pull back `η₂` by `L(w) = c • w` to get an ambient holomorphic extension of `ω` near `z`
    let L : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) := c • ContinuousLinearMap.id ℂ _
    let W' : Set (Fin (N + 1) → ℂ) := L ⁻¹' W₂
    let η' : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ :=
      fun w => (η₂ (L w)).compContinuousLinearMap L
    have hW' : IsOpen W' := hspec₂.1.preimage L.continuous
    have hzW' : z ∈ W' := hspec₂.2.1
    have hd' : DifferentiableOn ℂ η' W' := by
      intro w hw
      have h1 : DifferentiableAt ℂ (fun y => η₂ (L y)) w :=
        (hspec₂.2.2.1.differentiableAt (hspec₂.1.mem_nhds hw)).comp w L.differentiableAt
      have h2 : DifferentiableAt ℂ (fun _ : Fin (N + 1) → ℂ => L) w := differentiableAt_const L
      exact (h1.continuousAlternatingMapCompContinuousLinearMap h2).differentiableWithinAt
    have hagree : ∀ w ∈ X.coneOfOpen U, w ∈ W₁ → w ∈ W' →
        ∀ u : Fin p → X.coneTangentSpace w,
          η₁ w (fun i => (u i : Fin (N + 1) → ℂ)) = η' w (fun i => (u i : Fin (N + 1) → ℂ)) := by
      intro w hwU hw₁ hw' u
      rw [← hspec₁.2.2.2 w hwU hw₁ u]
      have hcwU : c • w ∈ X.coneOfOpen U := X.smul_mem_coneOfOpen hc hwU
      have h2 := hspec₂.2.2.2 (c • w) hcwU hw'
        (fun i => ⟨c • (u i : Fin (N + 1) → ℂ), X.smul_mem_coneTangentSpace c (u i).2⟩)
      rw [ω.invariant c hc w hwU u] at h2
      simpa [η', L, Function.comp_def] using h2
    have hwd := extDeriv_eq_of_eq_on_cone X hz hspec₁.1 hspec₁.2.1 hspec₁.2.2.1 hW' hzW' hd' hagree v
    have hpb := extDeriv_pullback (ω := η₂) (f := L) (x := z) (r := (2 : WithTop ℕ∞))
      (hspec₂.2.2.1.differentiableAt (hspec₂.1.mem_nhds hspec₂.2.1))
      L.contDiff.contDiffAt (by simp)
    have hpb_eq : extDeriv η' z = (extDeriv η₂ (c • z)).compContinuousLinearMap L := by
      have hfL : ∀ x, fderiv ℂ L x = L := fun x => L.fderiv
      have hLz : L z = c • z := by simp [L]
      rw [hLz] at hpb
      simpa [η', hfL] using hpb
    change extDeriv η₂ (c • z) (fun i => c • (v i : Fin (N + 1) → ℂ)) =
      extDeriv η₁ z (fun i => (v i : Fin (N + 1) → ℂ))
    rw [hwd, hpb_eq]
    rfl
  locallyHolomorphic z₀ hz₀ := by
    obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z₀ hz₀
    refine ⟨W, extDeriv η, hW, hzW, ?_, ?_⟩
    · have hdf : DifferentiableOn ℂ (fderiv ℂ η) W :=
        differentiableOn_fderiv_of_differentiableOn hW hd
      intro z hz
      have h1 : DifferentiableAt ℂ (fderiv ℂ η) z := hdf.differentiableAt (hW.mem_nhds hz)
      have h2 : DifferentiableAt ℂ
          (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Fin (N + 1) → ℂ) ℂ (n := p))
          (fderiv ℂ η z) :=
        ContinuousLinearMap.differentiableAt _
      exact (h2.comp z h1).differentiableWithinAt
    · intro z hzU hzW' v
      let W₁ := (ω.locallyHolomorphic z hzU).choose
      let η₁ := (ω.locallyHolomorphic z hzU).choose_spec.choose
      have hspec₁ := (ω.locallyHolomorphic z hzU).choose_spec.choose_spec
      exact extDeriv_eq_of_eq_on_cone X hzU hspec₁.1 hspec₁.2.1 hspec₁.2.2.1 hW hzW' hd
        (fun w hwU hw₁ hw u => by rw [← hspec₁.2.2.2 w hwU hw₁ u, heq w hwU hw u]) v

/-- Evaluation formula for `holExtDerivSection` using any local ambient holomorphic extension. -/
lemma holExtDerivSection_apply_eq {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U : Opens X.topCat} (ω : HolForm X U p) {z₀ : Fin (N + 1) → ℂ} (hz₀ : z₀ ∈ X.coneOfOpen U)
    {W : Set (Fin (N + 1) → ℂ)}
    {η : (Fin (N + 1) → ℂ) → (Fin (N + 1) → ℂ) [⋀^Fin p]→L[ℂ] ℂ}
    (hW : IsOpen W) (hzW : z₀ ∈ W) (hd : DifferentiableOn ℂ η W)
    (heq : ∀ z (hzU : z ∈ X.coneOfOpen U), z ∈ W → ∀ v : Fin p → X.coneTangentSpace z,
      ω.toFun z hzU v = η z (fun i => (v i : Fin (N + 1) → ℂ)))
    (v : Fin (p + 1) → X.coneTangentSpace z₀) :
    (holExtDerivSection X U p ω).toFun z₀ hz₀ v =
      extDeriv η z₀ (fun i => (v i : Fin (N + 1) → ℂ)) := by
  let hspec := (ω.locallyHolomorphic z₀ hz₀).choose_spec.choose_spec
  exact extDeriv_eq_of_eq_on_cone X hz₀ hspec.1 hspec.2.1 hspec.2.2.1 hW hzW hd
    (fun w hwU hw₁ hw u => by rw [← hspec.2.2.2 w hwU hw₁ u, heq w hwU hw u]) v

lemma holExtDerivSection_zero {N d p : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat) :
    holExtDerivSection X U p 0 = 0 := by
  ext z hz v
  rw [holExtDerivSection_apply_eq X 0 hz isOpen_univ trivial (differentiableOn_const 0)
    (fun _ _ _ _ => rfl)]
  simp [extDeriv, ContinuousAlternatingMap.alternatizeUncurryFin_apply]

lemma holExtDerivSection_add {N d p : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat)
    (ω₁ ω₂ : HolForm X U p) :
    holExtDerivSection X U p (ω₁ + ω₂) =
      holExtDerivSection X U p ω₁ + holExtDerivSection X U p ω₂ := by
  ext z hz v
  obtain ⟨W₁, η₁, hW₁, hz₁, hd₁, heq₁⟩ := ω₁.locallyHolomorphic z hz
  obtain ⟨W₂, η₂, hW₂, hz₂, hd₂, heq₂⟩ := ω₂.locallyHolomorphic z hz
  have hd12 : DifferentiableOn ℂ (η₁ + η₂) (W₁ ∩ W₂) :=
    (hd₁.mono inter_subset_left).add (hd₂.mono inter_subset_right)
  rw [holExtDerivSection_apply_eq X (ω₁ + ω₂) hz (hW₁.inter hW₂) ⟨hz₁, hz₂⟩ hd12
    (fun w hwU ⟨hw₁, hw₂⟩ u => by simp [heq₁ w hwU hw₁ u, heq₂ w hwU hw₂ u])]
  rw [HolForm.add_toFun, AlternatingMap.add_apply,
    holExtDerivSection_apply_eq X ω₁ hz hW₁ hz₁ hd₁ heq₁,
    holExtDerivSection_apply_eq X ω₂ hz hW₂ hz₂ hd₂ heq₂]
  rw [extDeriv_add (hd₁.differentiableAt (hW₁.mem_nhds hz₁))
    (hd₂.differentiableAt (hW₂.mem_nhds hz₂))]
  rfl

lemma holExtDerivSection_smul {N d p : ℕ} (X : SmoothProjectiveVariety N d) (U : Opens X.topCat)
    (c : ℂ) (ω : HolForm X U p) :
    holExtDerivSection X U p (c • ω) = c • holExtDerivSection X U p ω := by
  ext z hz v
  obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z hz
  rw [holExtDerivSection_apply_eq X (c • ω) hz hW hzW (hd.const_smul c)
    (fun w hwU hww u => by simp [heq w hwU hww u])]
  rw [HolForm.smul_toFun, AlternatingMap.smul_apply,
    holExtDerivSection_apply_eq X ω hz hW hzW hd heq]
  rw [extDeriv_smul c η]
  rfl

lemma holExtDerivSection_restrict {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    {U V : Opens X.topCat} (h : U ≤ V) (ω : HolForm X V p) :
    (holExtDerivSection X V p ω).restrict h = holExtDerivSection X U p (ω.restrict h) := by
  ext z hz v
  obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z (X.coneOfOpen_mono h hz)
  rw [HolForm.restrict_toFun,
    holExtDerivSection_apply_eq X ω (X.coneOfOpen_mono h hz) hW hzW hd heq,
    holExtDerivSection_apply_eq X (ω.restrict h) hz hW hzW hd
      (fun w hwU hww u => heq w (X.coneOfOpen_mono h hwU) hww u)]

lemma holExtDerivSection_comp_zero {N d p : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (ω : HolForm X U p) :
    holExtDerivSection X U (p + 1) (holExtDerivSection X U p ω) = 0 := by
  ext z hz v
  obtain ⟨W, η, hW, hzW, hd, heq⟩ := ω.locallyHolomorphic z hz
  have hcd : ContDiffOn ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) η W :=
    contDiffOn_infty_of_differentiableOn hW hd
  have hd_ext : DifferentiableOn ℂ (extDeriv η) W := by
    have hdf : DifferentiableOn ℂ (fderiv ℂ η) W :=
      differentiableOn_fderiv_of_differentiableOn hW hd
    intro w hw
    have h1 : DifferentiableAt ℂ (fderiv ℂ η) w := hdf.differentiableAt (hW.mem_nhds hw)
    have h2 : DifferentiableAt ℂ
        (ContinuousAlternatingMap.alternatizeUncurryFinCLM ℂ (Fin (N + 1) → ℂ) ℂ (n := p))
        (fderiv ℂ η w) := ContinuousLinearMap.differentiableAt _
    exact (h2.comp w h1).differentiableWithinAt
  rw [holExtDerivSection_apply_eq X (holExtDerivSection X U p ω) hz hW hzW hd_ext
    (fun w hwU hww u => holExtDerivSection_apply_eq X ω hwU hW hww hd heq u)]
  have hcd_at : ContDiffAt ℂ ((⊤ : ℕ∞) : WithTop ℕ∞) η z := hcd.contDiffAt (hW.mem_nhds hzW)
  have hdd := extDeriv_extDeriv_apply hcd_at (by
    simpa using (WithTop.coe_le_coe.mpr (le_top : (2 : ℕ∞) ≤ ⊤)))
  rw [hdd]
  rfl

/-- Exterior derivative as an additive homomorphism on sections over `U`. -/
noncomputable def holExtDerivAddHom {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (p : ℕ) : HolForm X U p →+ HolForm X U (p + 1) where
  toFun := holExtDerivSection X U p
  map_zero' := holExtDerivSection_zero X U
  map_add' := holExtDerivSection_add X U

/-- The holomorphic exterior derivative sheaf morphism `d : Ω^{p,hol}_{X^an} ⟶ Ω^{p+1,hol}_{X^an}`. -/
noncomputable def holExtDeriv {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    holFormSheaf X p ⟶ holFormSheaf X (p + 1) :=
  ⟨{ app := fun U => AddCommGrpCat.ofHom (holExtDerivAddHom X U.unop p)
     naturality := fun U V f => by
       ext ω
       exact (holExtDerivSection_restrict X (leOfHom f.unop) ω).symm }⟩

/-- The exterior derivative satisfies `d ∘ d = 0`. -/
theorem holExtDeriv_comp_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) :
    holExtDeriv X p ≫ holExtDeriv X (p + 1) = 0 := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U ω
  exact holExtDerivSection_comp_zero X U.unop ω

/-- The exterior derivative is `ℂ`-linear. -/
theorem holExtDeriv_smul {N d : ℕ} (X : SmoothProjectiveVariety N d) (p : ℕ) (c : ℂ) :
    holFormSmul X p c ≫ holExtDeriv X p = holExtDeriv X p ≫ holFormSmul X (p + 1) c := by
  apply CategoryTheory.Sheaf.hom_ext
  ext U ω
  exact holExtDerivSection_smul X U.unop c ω

/- ### Holomorphic de Rham cochain complex, `ℂ`-action, and constant-sheaf inclusion -/

/-- Degree-`n` sheaf of the holomorphic de Rham complex: `Ω^{p,hol}_{X^an}` for `n = p ≥ 0`
and `0` for `n < 0`. -/
noncomputable def holDeRhamObj {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    ℤ → CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}
  | Int.ofNat p => holFormSheaf X p
  | Int.negSucc _ => 0

/-- Differential of the holomorphic de Rham complex. -/
noncomputable def holDeRhamDiff {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    ∀ i j : ℤ, holDeRhamObj X i ⟶ holDeRhamObj X j
  | Int.ofNat p, Int.ofNat q =>
      if h : p + 1 = q then
        (holExtDeriv X p : holDeRhamObj X (Int.ofNat p) ⟶ holDeRhamObj X (Int.ofNat (p + 1))) ≫
          eqToHom (by rw [h]; rfl)
      else 0
  | _, _ => 0

/-- The holomorphic de Rham cochain complex `Ω^{•,hol}_{X^an}` in
`CochainComplex (CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}) ℤ`. -/
noncomputable def holDeRhamComplex {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    CochainComplex
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}) ℤ where
  X := holDeRhamObj X
  d := holDeRhamDiff X
  shape i j hij := by
    cases i with
    | ofNat p =>
      cases j with
      | ofNat q =>
        have hne : p + 1 ≠ q := by
          intro h
          apply hij
          change (p : ℤ) + 1 = (q : ℤ)
          exact_mod_cast h
        simp [holDeRhamDiff, hne]
      | negSucc _ => rfl
    | negSucc _ =>
      cases j <;> rfl
  d_comp_d' i j k hij hjk := by
    cases i with
    | ofNat p =>
      cases j with
      | ofNat q =>
        cases k with
        | ofNat r =>
          have hpq : p + 1 = q := by
            have h : (p : ℤ) + 1 = (q : ℤ) := hij
            omega
          have hqr : q + 1 = r := by
            have h : (q : ℤ) + 1 = (r : ℤ) := hjk
            omega
          subst hpq
          subst hqr
          simp only [holDeRhamDiff, ↓reduceDIte]
          exact holExtDeriv_comp_zero X p
        | negSucc _ => simp [holDeRhamDiff]
      | negSucc _ => simp [holDeRhamDiff]
    | negSucc _ => simp [holDeRhamDiff]

/-- Scalar multiplication by `c : ℂ` as an endomorphism of `holDeRhamComplex X`. -/
noncomputable def holDeRhamSmulHom {N d : ℕ} (X : SmoothProjectiveVariety N d) (c : ℂ) :
    holDeRhamComplex X ⟶ holDeRhamComplex X where
  f n :=
    match n with
    | Int.ofNat p => holFormSmul X p c
    | Int.negSucc _ => 0
  comm' i j hij := by
    cases i with
    | ofNat p =>
      cases j with
      | ofNat q =>
        have hpq : p + 1 = q := by
          have h : (p : ℤ) + 1 = (q : ℤ) := hij
          omega
        subst hpq
        simp only [holDeRhamComplex, holDeRhamDiff, ↓reduceDIte]
        exact holExtDeriv_smul X p c
      | negSucc _ =>
        exact (Limits.isZero_zero _).eq_of_tgt _ _
    | negSucc _ =>
      exact (Limits.isZero_zero _).eq_of_src _ _

/-- The `ℂ`-action on `holDeRhamComplex X` as a ring homomorphism `ℂ →+* End (holDeRhamComplex X)`. -/
noncomputable def holDeRhamSmul {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    ℂ →+* CategoryTheory.End (holDeRhamComplex X) where
  toFun c := CategoryTheory.End.of (holDeRhamSmulHom X c)
  map_one' := by
    apply CategoryTheory.End.ext
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | ofNat p =>
      change holFormSmul X p 1 = 𝟙 (holFormSheaf X p)
      apply CategoryTheory.Sheaf.hom_ext
      ext U ω
      exact one_smul ℂ (α := HolForm X U.unop p) ω
    | negSucc _ =>
      exact (Limits.isZero_zero _).eq_of_src _ _
  map_mul' c₁ c₂ := by
    apply CategoryTheory.End.ext
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | ofNat p =>
      change holFormSmul X p (c₁ * c₂) = holFormSmul X p c₂ ≫ holFormSmul X p c₁
      apply CategoryTheory.Sheaf.hom_ext
      ext U ω
      let ω' : HolForm X U.unop p := ω
      exact mul_smul c₁ c₂ ω'
    | negSucc _ =>
      exact (Limits.isZero_zero _).eq_of_src _ _
  map_zero' := by
    apply CategoryTheory.End.ext
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | ofNat p =>
      change holFormSmul X p 0 = 0
      apply CategoryTheory.Sheaf.hom_ext
      ext U ω
      let ω' : HolForm X U.unop p := ω
      exact zero_smul ℂ ω'
    | negSucc _ =>
      exact (Limits.isZero_zero _).eq_of_src _ _
  map_add' c₁ c₂ := by
    apply CategoryTheory.End.ext
    apply HomologicalComplex.hom_ext
    intro n
    cases n with
    | ofNat p =>
      change holFormSmul X p (c₁ + c₂) = holFormSmul X p c₁ + holFormSmul X p c₂
      apply CategoryTheory.Sheaf.hom_ext
      ext U ω
      let ω' : HolForm X U.unop p := ω
      exact add_smul c₁ c₂ ω'
    | negSucc _ =>
      exact (Limits.isZero_zero _).eq_of_src _ _

/-- Constant holomorphic `0`-form with value `c : ℂ` on an open subset `U ⊆ X`. -/
noncomputable def constHolForm {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (c : ℂ) : HolForm X U 0 where
  toFun z _ := AlternatingMap.constOfIsEmpty ℂ (X.coneTangentSpace z) (Fin 0) c
  horizontal _ _ _ := fun ⟨i, _⟩ => Fin.elim0 i
  invariant _ _ _ _ _ := by simp
  locallyHolomorphic _ _ :=
    ⟨Set.univ, fun _ => ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin (N + 1) → ℂ) (Fin 0) c,
      isOpen_univ, trivial, differentiableOn_const _, fun _ _ _ _ => by simp⟩

/-- Constant holomorphic `0`-forms as an additive homomorphism `ℂ →+ HolForm X U 0`. -/
noncomputable def constHolFormAddHom {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) : ℂ →+ HolForm X U 0 where
  toFun := constHolForm X U
  map_zero' := by ext z hz v; simp [constHolForm]
  map_add' c₁ c₂ := by ext z hz v; simp [constHolForm]

lemma holExtDerivSection_constHolForm {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (U : Opens X.topCat) (c : ℂ) :
    holExtDerivSection X U 0 (constHolForm X U c) = 0 := by
  ext z hz v
  rw [holExtDerivSection_apply_eq X (constHolForm X U c) hz isOpen_univ trivial
    (differentiableOn_const
      (ContinuousAlternatingMap.constOfIsEmpty ℂ (Fin (N + 1) → ℂ) (Fin 0) c))
    (fun _ _ _ _ => by simp [constHolForm])]
  rw [extDeriv_constOfIsEmpty, fderiv_const_apply]
  simp

/-- Canonical sheaf inclusion from the constant sheaf `ℂ_X` to holomorphic `0`-forms `Ω^{0,hol}_{X^an}`. -/
noncomputable def constToHolFormZero {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    (constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj
      (AddCommGrpCat.of ℂ) ⟶ holFormSheaf X 0 :=
  ((constantSheafAdj (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}
    Limits.isTerminalTop).homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 0)).symm
    (AddCommGrpCat.ofHom (constHolFormAddHom X ⊤))

lemma constToHolFormZero_comp_extDeriv_zero {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    constToHolFormZero X ≫ holExtDeriv X 0 = 0 := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}
    Limits.isTerminalTop
  let g : AddCommGrpCat.of ℂ ⟶
      ((sheafSections (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj (op ⊤)).obj
        (holFormSheaf X 0) :=
    AddCommGrpCat.ofHom (constHolFormAddHom X ⊤)
  change (adj.homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 0)).symm g ≫ holExtDeriv X 0 = 0
  rw [← adj.homEquiv_naturality_right_symm]
  have hzero : g ≫
      ((sheafSections (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj (op ⊤)).map
        (holExtDeriv X 0) = 0 := by
    ext c
    exact holExtDerivSection_constHolForm X ⊤ c
  rw [hzero]
  apply (adj.homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 1)).injective
  simp [Adjunction.homEquiv_unit]

lemma constToHolFormZero_smul {N d : ℕ} (X : SmoothProjectiveVariety N d) (c : ℂ) :
    ((constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).map
      (AddCommGrpCat.ofHom (LinearMap.lsmul ℂ ℂ c).toAddMonoidHom)) ≫ constToHolFormZero X =
      constToHolFormZero X ≫ holFormSmul X 0 c := by
  let adj := constantSheafAdj (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}
    Limits.isTerminalTop
  let g : AddCommGrpCat.of ℂ ⟶
      ((sheafSections (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj (op ⊤)).obj
        (holFormSheaf X 0) :=
    AddCommGrpCat.ofHom (constHolFormAddHom X ⊤)
  change ((constantSheaf _ _).map (AddCommGrpCat.ofHom (LinearMap.lsmul ℂ ℂ c).toAddMonoidHom)) ≫
    (adj.homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 0)).symm g =
    (adj.homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 0)).symm g ≫ holFormSmul X 0 c
  rw [← adj.homEquiv_naturality_left_symm, ← adj.homEquiv_naturality_right_symm]
  apply congrArg ((adj.homEquiv (AddCommGrpCat.of ℂ) (holFormSheaf X 0)).symm)
  ext a
  apply HolForm.ext
  intro z hz v
  change (constHolForm X ⊤ (c * a)).toFun z hz v = (c • constHolForm X ⊤ a).toFun z hz v
  simp [constHolForm]

/-- The canonical inclusion of the constant sheaf `ℂ_X` (placed in degree `0`) into the
holomorphic de Rham complex `Ω^{•,hol}_{X^an}`. -/
noncomputable def constToHolDeRham {N d : ℕ} (X : SmoothProjectiveVariety N d) :
    (CochainComplex.singleFunctor
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}) 0).obj
      ((constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj
        (AddCommGrpCat.of ℂ)) ⟶
      holDeRhamComplex X where
  f n :=
    if h : n = 0 then
      (HomologicalComplex.singleObjXIsoOfEq (ComplexShape.up ℤ) 0 _ n h).hom ≫
        constToHolFormZero X ≫ eqToHom (by subst h; rfl)
    else 0
  comm' i j hij := by
    by_cases hi : i = 0
    · subst hi
      have hj : j = 1 := by
        have h : (0 : ℤ) + 1 = j := hij
        omega
      subst hj
      simp only [CochainComplex.singleFunctor, CochainComplex.singleFunctors,
        HomologicalComplex.single_obj_d, Limits.zero_comp, ↓reduceDIte]
      change ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
        constToHolFormZero X ≫ 𝟙 (holFormSheaf X 0)) ≫
          (holExtDeriv X 0 ≫ 𝟙 (holFormSheaf X 1)) = 0
      rw [Category.comp_id, Category.comp_id, Category.assoc,
        constToHolFormZero_comp_extDeriv_zero, Limits.comp_zero]
    · rw [dif_neg hi, Limits.zero_comp]
      have hd : ((CochainComplex.singleFunctor
          (CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}) 0).obj
          ((constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).obj
            (AddCommGrpCat.of ℂ))).d i j = 0 :=
        HomologicalComplex.single_obj_d _ _ _ _ _
      rw [hd, Limits.zero_comp]

/-- The constant-sheaf inclusion `constToHolDeRham X` is `ℂ`-equivariant with respect to
`holDeRhamSmul X`. -/
theorem constToHolDeRham_smul {N d : ℕ} (X : SmoothProjectiveVariety N d) (c : ℂ) :
    ((CochainComplex.singleFunctor
        (CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}) 0).map
      ((constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom (LinearMap.lsmul ℂ ℂ c).toAddMonoidHom))) ≫
      constToHolDeRham X =
      constToHolDeRham X ≫ (holDeRhamSmul X c).asHom := by
  apply HomologicalComplex.from_single_hom_ext
  simp only [HomologicalComplex.comp_f, constToHolDeRham, holDeRhamSmul, holDeRhamSmulHom,
    RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, ↓reduceDIte]
  change ((HomologicalComplex.single
      (CategoryTheory.Sheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0})
      (ComplexShape.up ℤ) 0).map
      ((constantSheaf (Opens.grothendieckTopology X.topCat) AddCommGrpCat.{0}).map
        (AddCommGrpCat.ofHom (LinearMap.lsmul ℂ ℂ c).toAddMonoidHom))).f 0 ≫
      (HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
        constToHolFormZero X ≫ 𝟙 (holFormSheaf X 0) =
    ((HomologicalComplex.singleObjXSelf (ComplexShape.up ℤ) 0 _).hom ≫
      constToHolFormZero X ≫ 𝟙 (holFormSheaf X 0)) ≫ holFormSmul X 0 c
  rw [Category.comp_id, HomologicalComplex.single_map_f_self, Category.assoc, Category.assoc,
    Iso.inv_hom_id_assoc, constToHolFormZero_smul, Category.assoc]

/-- The holomorphic de Rham complex is zero in all negative degrees. -/
theorem holDeRhamComplex_isZero_of_lt {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (n : ℤ) (hn : n < 0) :
    Limits.IsZero ((holDeRhamComplex X).X n) := by
  cases n with
  | ofNat p =>
    change (p : ℤ) < 0 at hn
    omega
  | negSucc _ => exact Limits.isZero_zero _

/-- The holomorphic de Rham complex is zero in all degrees strictly greater than `d`. -/
theorem holDeRhamComplex_isZero_of_gt {N d : ℕ} (X : SmoothProjectiveVariety N d)
    (n : ℤ) (hn : n > (d : ℤ)) :
    Limits.IsZero ((holDeRhamComplex X).X n) := by
  cases n with
  | negSucc _ => omega
  | ofNat p =>
    have hp : p > d := by
      change (p : ℤ) > (d : ℤ) at hn
      omega
    change Limits.IsZero (holFormSheaf X p)
    rw [Limits.IsZero.iff_id_eq_zero]
    apply CategoryTheory.Sheaf.hom_ext
    ext U ω
    exact @Subsingleton.elim (HolForm X U.unop p) (holForm_subsingleton_of_gt X hp U.unop) _ _

end AlgebraicGeometry.Hodge
