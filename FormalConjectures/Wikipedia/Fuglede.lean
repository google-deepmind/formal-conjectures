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

public import FormalConjecturesUtil

/-!
# Fuglede's conjecture in dimensions 1 and 2

*References:*
- [Fuglede's conjecture](https://en.wikipedia.org/wiki/Fuglede%27s_conjecture)
- [Zh26] [Zhang, Tao, *Both directions of Fuglede's conjecture fail in dimension two*,
  arXiv:2607.15632 (2026)](https://arxiv.org/abs/2607.15632)
-/

@[expose] public section

namespace Fuglede

open MeasureTheory

/--
**Fuglede's conjecture** in dimension `n`: A bounded subset of ℝ^n with positive Lebesgue measure is spectral iff it tiles ℝ^n by translation.
-/
def FugledeConjectureFor (n : ℕ) : Prop :=
  ∀ Ω : Set (Fin n → ℝ),
    Bornology.IsBounded Ω → MeasurableSet Ω → 0 < volume Ω →
      (isSpectral Ω ↔ tilesByTranslation Ω)

/--
**Fuglede's conjecture** in one dimension: A bounded subset of ℝ with positive Lebesgue measure is spectral iff it tiles ℝ by translation.
-/
@[category research open, question, AMS 42 46 47]
theorem FugledeConjecture.variants.dim_1 :
    FugledeConjectureFor 1 := by
  sorry

section

set_option linter.style.ams_attribute false
set_option linter.style.category_attribute false

namespace FugledeDim2.Bridge

/-
# Analytic Bridge for Disproving 2D Fuglede's Conjecture

This file provides a self-contained, zero-`sorry` analytic bridge from discrete spectral
non-tiling sets in `ℤ × ℤ` to `¬ FugledeConjectureFor 2`.
-/

open MeasureTheory Set Complex
open scoped InnerProductSpace BigOperators Matrix

/- ## Section 1: Unit squares and square unions -/

/-- The half-open unit square `[a.1, a.1 + 1) × [a.2, a.2 + 1)` in `ℝ²`. -/
def unitSquare (a : ℤ × ℤ) : Set (Fin 2 → ℝ) :=
  {x | (a.1 : ℝ) ≤ x 0 ∧ x 0 < (a.1 : ℝ) + 1 ∧ (a.2 : ℝ) ≤ x 1 ∧ x 1 < (a.2 : ℝ) + 1}

/-- The finite union of unit squares indexed by `A : Finset (ℤ × ℤ)`. -/
def squareUnion (A : Finset (ℤ × ℤ)) : Set (Fin 2 → ℝ) :=
  ⋃ a ∈ A, unitSquare a

def intVec (a : ℤ × ℤ) : Fin 2 → ℝ := ![(a.1 : ℝ), (a.2 : ℝ)]

@[simp]
lemma intVec_zero (a : ℤ × ℤ) : intVec a 0 = (a.1 : ℝ) := rfl

@[simp]
lemma intVec_one (a : ℤ × ℤ) : intVec a 1 = (a.2 : ℝ) := rfl

lemma unitSquare_eq_pi (a : ℤ × ℤ) :
    unitSquare a =
      Set.univ.pi ![Set.Ico (a.1 : ℝ) ((a.1 : ℝ) + 1), Set.Ico (a.2 : ℝ) ((a.2 : ℝ) + 1)] := by
  ext x
  simp only [unitSquare, Set.mem_ofPred_eq, Set.mem_univ_pi, Fin.forall_fin_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_Ico]
  tauto

lemma measurableSet_unitSquare (a : ℤ × ℤ) : MeasurableSet (unitSquare a) := by
  rw [unitSquare_eq_pi]
  refine MeasurableSet.univ_pi fun i => ?_
  fin_cases i <;> exact measurableSet_Ico

lemma volume_unitSquare (a : ℤ × ℤ) : volume (unitSquare a) = 1 := by
  rw [unitSquare_eq_pi]
  change (Measure.pi fun _ : Fin 2 => (volume : Measure ℝ)) _ = 1
  rw [Measure.pi_pi]
  simp [Fin.prod_univ_two, Real.volume_Ico]

lemma disjoint_unitSquare {a b : ℤ × ℤ} (hab : a ≠ b) :
    Disjoint (unitSquare a) (unitSquare b) := by
  rw [Set.disjoint_left]
  intro x hxa hxb
  rcases hxa with ⟨ha1l, ha1r, ha2l, ha2r⟩
  rcases hxb with ⟨hb1l, hb1r, hb2l, hb2r⟩
  apply hab
  ext
  · have h1 : (a.1 : ℝ) < (b.1 : ℝ) + 1 := lt_of_le_of_lt ha1l hb1r
    have h2 : (b.1 : ℝ) < (a.1 : ℝ) + 1 := lt_of_le_of_lt hb1l ha1r
    have h1' : a.1 < b.1 + 1 := by exact_mod_cast h1
    have h2' : b.1 < a.1 + 1 := by exact_mod_cast h2
    omega
  · have h1 : (a.2 : ℝ) < (b.2 : ℝ) + 1 := lt_of_le_of_lt ha2l hb2r
    have h2 : (b.2 : ℝ) < (a.2 : ℝ) + 1 := lt_of_le_of_lt hb2l ha2r
    have h1' : a.2 < b.2 + 1 := by exact_mod_cast h1
    have h2' : b.2 < a.2 + 1 := by exact_mod_cast h2
    omega

lemma isBounded_unitSquare (a : ℤ × ℤ) : Bornology.IsBounded (unitSquare a) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  refine ⟨max (|(a.1 : ℝ)| + 1) (|(a.2 : ℝ)| + 1), fun x hx => ?_⟩
  rcases hx with ⟨h0l, h0r, h1l, h1r⟩
  rw [Metric.mem_closedBall, dist_zero_right, pi_norm_le_iff_of_nonneg (by positivity)]
  intro i
  fin_cases i
  · simp only [Real.norm_eq_abs]
    have : |x 0| ≤ |(a.1 : ℝ)| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (a.1 : ℝ), le_abs_self (a.1 : ℝ)]
    exact le_trans this (le_max_left _ _)
  · simp only [Real.norm_eq_abs]
    have : |x 1| ≤ |(a.2 : ℝ)| + 1 := by
      rw [abs_le]
      constructor <;> linarith [neg_abs_le (a.2 : ℝ), le_abs_self (a.2 : ℝ)]
    exact le_trans this (le_max_right _ _)

lemma isBounded_squareUnion (A : Finset (ℤ × ℤ)) : Bornology.IsBounded (squareUnion A) := by
  classical
  induction A using Finset.induction_on with
  | empty =>
    simp [squareUnion]
  | insert a s _ ih =>
    have h : squareUnion (insert a s) = unitSquare a ∪ squareUnion s := by
      simp [squareUnion]
    rw [h]
    exact (isBounded_unitSquare a).union ih

lemma measurableSet_squareUnion (A : Finset (ℤ × ℤ)) : MeasurableSet (squareUnion A) := by
  unfold squareUnion
  exact Finset.measurableSet_biUnion A fun a _ => measurableSet_unitSquare a

lemma volume_squareUnion (A : Finset (ℤ × ℤ)) : volume (squareUnion A) = A.card := by
  unfold squareUnion
  rw [measure_biUnion_finset (fun a _ b _ hab => disjoint_unitSquare hab)
    (fun a _ => measurableSet_unitSquare a)]
  simp [volume_unitSquare]

lemma pos_volume_squareUnion {A : Finset (ℤ × ℤ)} (hA : A.Nonempty) :
    0 < volume (squareUnion A) := by
  rw [volume_squareUnion]
  exact Nat.cast_pos.mpr hA.card_pos

lemma volume_squareUnion_ne_top (A : Finset (ℤ × ℤ)) : volume (squareUnion A) ≠ ⊤ := by
  rw [volume_squareUnion]
  exact ENNReal.natCast_ne_top A.card

/- ## Section 2: Measure-preserving change of variables & 2D Fourier uniqueness -/

noncomputable abbrev μ₀ : Measure ℝ := volume.restrict (Set.Ioc (0 : ℝ) 1)

instance : IsProbabilityMeasure μ₀ := by
  constructor
  simp [μ₀, Real.volume_Ioc]

lemma volume_restrict_Ico_eq_μ₀ :
    volume.restrict (Set.Ico (0 : ℝ) 1) = μ₀ :=
  Measure.restrict_congr_set Ico_ae_eq_Ioc

lemma volume_restrict_Ico_prod_eq :
    volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1) = μ₀.prod μ₀ := by
  rw [Measure.volume_eq_prod, ← Measure.prod_restrict, volume_restrict_Ico_eq_μ₀]

def shiftMap (a : ℤ × ℤ) : ℝ × ℝ ≃ᵐ (Fin 2 → ℝ) :=
  MeasurableEquiv.finTwoArrow.symm.trans (MeasurableEquiv.addLeft (intVec a))

lemma shiftMap_apply (a : ℤ × ℤ) (p : ℝ × ℝ) :
    shiftMap a p = ![(a.1 : ℝ) + p.1, (a.2 : ℝ) + p.2] := by
  ext i
  fin_cases i <;> simp [shiftMap, intVec]

lemma measurePreserving_shiftMap (a : ℤ × ℤ) :
    MeasurePreserving (shiftMap a) volume volume := by
  dsimp only [shiftMap]
  exact (measurePreserving_add_left volume (intVec a)).comp (volume_preserving_finTwoArrow ℝ).symm

lemma shiftMap_preimage_unitSquare (a : ℤ × ℤ) :
    shiftMap a ⁻¹' unitSquare a = Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 := by
  ext ⟨u, v⟩
  simp only [Set.mem_preimage, shiftMap_apply, unitSquare, Set.mem_ofPred_eq,
    Matrix.cons_val_zero, Matrix.cons_val_one, Set.mem_prod, Set.mem_Ico]
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩
  · rintro ⟨⟨h1, h2⟩, ⟨h3, h4⟩⟩
    exact ⟨by linarith, by linarith, by linarith, by linarith⟩

lemma setIntegral_unitSquare {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (a : ℤ × ℤ) (g : (Fin 2 → ℝ) → E) :
    ∫ x in unitSquare a, g x =
      ∫ p, g ![(a.1 : ℝ) + p.1, (a.2 : ℝ) + p.2] ∂(μ₀.prod μ₀) := by
  have h := (measurePreserving_shiftMap a).setIntegral_preimage_emb
    (shiftMap a).measurableEmbedding g (unitSquare a)
  rw [shiftMap_preimage_unitSquare, volume_restrict_Ico_prod_eq] at h
  rw [← h]
  congr 1 with p
  rw [shiftMap_apply]

lemma memLp_comp_shiftMap {a : ℤ × ℤ} {g : (Fin 2 → ℝ) → ℂ}
    (hg : MemLp g 2 (volume.restrict (unitSquare a))) :
    MemLp (fun p : ℝ × ℝ => g ![(a.1 : ℝ) + p.1, (a.2 : ℝ) + p.2]) 2 (μ₀.prod μ₀) := by
  have hmp : MeasurePreserving (shiftMap a) (μ₀.prod μ₀) (volume.restrict (unitSquare a)) := by
    rw [← volume_restrict_Ico_prod_eq, ← shiftMap_preimage_unitSquare a]
    exact (measurePreserving_shiftMap a).restrict_preimage_emb (shiftMap a).measurableEmbedding
      (unitSquare a)
  have := hg.comp_measurePreserving hmp
  convert this using 1
  ext p
  rw [Function.comp_apply, shiftMap_apply]

lemma exp_two_pi_I_int (n : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * n) = 1 := by
  have : (2 : ℂ) * Real.pi * Complex.I * n = n * (2 * Real.pi * Complex.I) := by ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I n

lemma norm_exp_I_mul_real (r : ℝ) :
    ‖Complex.exp (2 * Real.pi * Complex.I * r)‖ = 1 := by
  have : (2 : ℂ) * Real.pi * Complex.I * r = Complex.I * ((2 * Real.pi * r : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal]

lemma norm_exp_neg_I_mul_real (r : ℝ) :
    ‖Complex.exp (-(2 * Real.pi * Complex.I * r))‖ = 1 := by
  have : -((2 : ℂ) * Real.pi * Complex.I * r) = Complex.I * ((-(2 * Real.pi * r) : ℝ) : ℂ) := by
    push_cast; ring
  rw [this, Complex.norm_exp_I_mul_ofReal]

lemma integral_exp_two_pi_I_int_mul {n : ℤ} (hn : n ≠ 0) :
    ∫ u, Complex.exp (2 * Real.pi * Complex.I * n * u) ∂μ₀ = 0 := by
  have hc : (2 : ℂ) * Real.pi * Complex.I * n ≠ 0 := by
    refine mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero ?_) Complex.I_ne_zero) ?_
    · exact Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    · exact Int.cast_ne_zero.mpr hn
  have h1 : ∫ u, Complex.exp (2 * Real.pi * Complex.I * n * u) ∂μ₀ =
      ∫ u in (0 : ℝ)..1, Complex.exp ((2 * Real.pi * Complex.I * n) * u) := by
    rw [intervalIntegral.integral_of_le zero_le_one]
  rw [h1, integral_exp_mul_complex hc]
  simp only [Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
    exp_two_pi_I_int n, sub_self, zero_div]

lemma ae_eq_zero_of_fourier_eq_zero {g : ℝ → ℂ}
    (hg : MemLp g 2 μ₀)
    (h0 : ∀ n : ℤ, ∫ u, Complex.exp (-(2 * Real.pi * Complex.I * n * u)) * g u ∂μ₀ = 0) :
    g =ᵐ[μ₀] 0 := by
  have hfc : ∀ n : ℤ, fourierCoeffOn zero_lt_one g n = 0 := by
    intro n
    rw [fourierCoeffOn_eq_integral]
    simp only [sub_zero, div_one, one_smul]
    rw [intervalIntegral.integral_of_le zero_le_one]
    refine (integral_congr_ae (ae_of_all _ fun u => ?_)).trans (h0 n)
    rw [smul_eq_mul, fourier_coe_apply]
    congr 2
    push_cast
    ring
  have hparseval := tsum_sq_fourierCoeffOn zero_lt_one hg
  simp only [hfc, norm_zero, zero_pow two_ne_zero, tsum_zero, sub_zero, inv_one, one_smul] at hparseval
  rw [intervalIntegral.integral_of_le zero_le_one] at hparseval
  have hint_sq : Integrable (fun u => ‖g u‖ ^ 2) μ₀ :=
    (memLp_two_iff_integrable_sq_norm hg.aestronglyMeasurable).mp hg
  have h_ae_sq : (fun u => ‖g u‖ ^ 2) =ᵐ[μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hint_sq).mp hparseval.symm
  filter_upwards [h_ae_sq] with u hu
  simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hu ⊢
  exact hu

lemma sq_integral_le_integral_sq {f : ℝ → ℝ}
    (hf1 : Integrable f μ₀) (hf2 : Integrable (fun u => f u ^ 2) μ₀) :
    (∫ u, f u ∂μ₀) ^ 2 ≤ ∫ u, f u ^ 2 ∂μ₀ := by
  set c := ∫ u, f u ∂μ₀
  have hnn : 0 ≤ ∫ u, (f u - c) ^ 2 ∂μ₀ := integral_nonneg fun _ => sq_nonneg _
  have h1 : Integrable (fun u => f u ^ 2 - 2 * c * f u) μ₀ := hf2.sub (hf1.const_mul (2 * c))
  have hexp : ∫ u, (f u - c) ^ 2 ∂μ₀ =
      (∫ u, f u ^ 2 ∂μ₀) - 2 * c * (∫ u, f u ∂μ₀) + c ^ 2 := by
    have h_eq : (fun u => (f u - c) ^ 2) = fun u => (f u ^ 2 - 2 * c * f u) + c ^ 2 := by
      ext u; ring
    rw [h_eq, integral_add h1 (integrable_const (c ^ 2)),
      integral_sub hf2 (hf1.const_mul (2 * c)), integral_const_mul, integral_const]
    simp
  rw [hexp] at hnn
  dsimp only [c] at hnn
  linarith

lemma ae_eq_zero_of_fourier_prod_eq_zero {h : ℝ × ℝ → ℂ}
    (hh : MemLp h 2 (μ₀.prod μ₀))
    (h0 : ∀ m : ℤ × ℤ,
      ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) * h p
        ∂(μ₀.prod μ₀) = 0) :
    h =ᵐ[μ₀.prod μ₀] 0 := by
  set h' : ℝ × ℝ → ℂ := hh.aestronglyMeasurable.mk h
  have hh_eq : h =ᵐ[μ₀.prod μ₀] h' := hh.aestronglyMeasurable.ae_eq_mk
  have hh'_sm : StronglyMeasurable h' := hh.aestronglyMeasurable.stronglyMeasurable_mk
  have hh'_Lp : MemLp h' 2 (μ₀.prod μ₀) := hh.ae_eq hh_eq
  have hh'_sq : Integrable (fun p => ‖h' p‖ ^ 2) (μ₀.prod μ₀) :=
    (memLp_two_iff_integrable_sq_norm hh'_sm.aestronglyMeasurable).mp hh'_Lp
  have hh'_int : Integrable h' (μ₀.prod μ₀) := hh'_Lp.integrable one_le_two
  have h0' : ∀ m : ℤ × ℤ,
      ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) * h' p
        ∂(μ₀.prod μ₀) = 0 := by
    intro m
    rw [← h0 m]
    refine integral_congr_ae ?_
    filter_upwards [hh_eq] with p hp
    rw [hp]
  have hslice_zero : ∀ m₁ : ℤ,
      (fun u₀ => ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁) ∂μ₀)
        =ᵐ[μ₀] 0 := by
    intro m₁
    set g : ℝ → ℂ := fun u₀ =>
      ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁) ∂μ₀
    have hcont : Continuous (fun p : ℝ × ℝ => Complex.exp (-(2 * Real.pi * Complex.I * m₁ * p.2))) := by
      continuity
    have hnorm1 : ∀ u₁ : ℝ, ‖Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁))‖ = 1 := by
      intro u₁
      rw [← norm_exp_neg_I_mul_real ((m₁ : ℝ) * u₁)]
      congr 2
      push_cast; ring
    have hg_asm : AEStronglyMeasurable g μ₀ := by
      refine AEStronglyMeasurable.integral_prod_right'
        (f := fun p : ℝ × ℝ => Complex.exp (-(2 * Real.pi * Complex.I * m₁ * p.2)) * h' p) ?_
      exact hcont.aestronglyMeasurable.mul hh'_sm.aestronglyMeasurable
    have hg_sq_int : Integrable (fun u₀ => ‖g u₀‖ ^ 2) μ₀ := by
      refine (hh'_sq.integral_prod_left).mono' (hg_asm.norm.pow 2) ?_
      filter_upwards [hh'_int.norm.prod_right_ae, hh'_sq.prod_right_ae] with u₀ hu₀_1 hu₀_2
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      have h1 : ‖g u₀‖ ≤ ∫ u₁, ‖h' (u₀, u₁)‖ ∂μ₀ := by
        calc ‖g u₀‖
            ≤ ∫ u₁, ‖Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁)‖ ∂μ₀ :=
              norm_integral_le_integral_norm _
          _ = ∫ u₁, ‖h' (u₀, u₁)‖ ∂μ₀ := by
              congr 1 with u₁; rw [norm_mul, hnorm1 u₁, one_mul]
      have h2 : ‖g u₀‖ ^ 2 ≤ (∫ u₁, ‖h' (u₀, u₁)‖ ∂μ₀) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) h1 2
      exact le_trans h2 (sq_integral_le_integral_sq hu₀_1 hu₀_2)
    have hg_Lp : MemLp g 2 μ₀ :=
      (memLp_two_iff_integrable_sq_norm hg_asm).mpr hg_sq_int
    refine ae_eq_zero_of_fourier_eq_zero hg_Lp fun m₀ => ?_
    have hint_prod : Integrable (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2))) * h' p) (μ₀.prod μ₀) := by
      refine hh'_int.norm.mono' ?_ (ae_of_all _ fun p => ?_)
      · exact (by continuity : Continuous fun p : ℝ × ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2)))).aestronglyMeasurable.mul
          hh'_sm.aestronglyMeasurable
      · rw [norm_mul]
        have := norm_exp_neg_I_mul_real ((m₀ : ℝ) * p.1 + (m₁ : ℝ) * p.2)
        have h'n : ‖Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2)))‖ = 1 := by
          convert this using 2; push_cast; ring
        rw [h'n, one_mul]
    have hsplit : ∀ u₀ u₁ : ℝ,
        Complex.exp (-(2 * Real.pi * Complex.I * m₀ * u₀)) *
          (Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁)) =
        Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * u₀ + m₁ * u₁))) * h' (u₀, u₁) := by
      intro u₀ u₁
      rw [← mul_assoc, ← Complex.exp_add]
      congr 2; ring
    calc ∫ u₀, Complex.exp (-(2 * Real.pi * Complex.I * m₀ * u₀)) * g u₀ ∂μ₀
        = ∫ u₀, ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₀ * u₀)) *
            (Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁)) ∂μ₀ ∂μ₀ := by
          dsimp only [g]
          congr 1 with u₀
          rw [integral_const_mul]
      _ = ∫ u₀, ∫ u₁,
            Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * u₀ + m₁ * u₁))) * h' (u₀, u₁) ∂μ₀ ∂μ₀ := by
          congr 1 with u₀
          congr 1 with u₁
          exact hsplit u₀ u₁
      _ = ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m₀ * p.1 + m₁ * p.2))) * h' p ∂(μ₀.prod μ₀) :=
          (integral_prod _ hint_prod).symm
      _ = 0 := h0' (m₀, m₁)
  have h_ae_u0 : ∀ᵐ u₀ ∂μ₀,
      Integrable (fun u₁ => ‖h' (u₀, u₁)‖ ^ 2) μ₀ ∧
      ∀ m₁ : ℤ, ∫ u₁, Complex.exp (-(2 * Real.pi * Complex.I * m₁ * u₁)) * h' (u₀, u₁) ∂μ₀ = 0 := by
    filter_upwards [hh'_sq.prod_right_ae, ae_all_iff.mpr hslice_zero] with u₀ hu₀_sq hu₀_m1
    exact ⟨hu₀_sq, hu₀_m1⟩
  have h_ae_int_zero : (fun u₀ => ∫ u₁, ‖h' (u₀, u₁)‖ ^ 2 ∂μ₀) =ᵐ[μ₀] fun _ => 0 := by
    filter_upwards [h_ae_u0] with u₀ ⟨hu₀_sq, hu₀_m1⟩
    have hsm_slice : StronglyMeasurable (fun u₁ => h' (u₀, u₁)) :=
      hh'_sm.comp_measurable measurable_prodMk_left
    have hLp_slice : MemLp (fun u₁ => h' (u₀, u₁)) 2 μ₀ :=
      (memLp_two_iff_integrable_sq_norm hsm_slice.aestronglyMeasurable).mpr hu₀_sq
    have hzero_slice : (fun u₁ => h' (u₀, u₁)) =ᵐ[μ₀] 0 :=
      ae_eq_zero_of_fourier_eq_zero hLp_slice hu₀_m1
    have hsq_slice : (fun u₁ => ‖h' (u₀, u₁)‖ ^ 2) =ᵐ[μ₀] fun _ => 0 := by
      filter_upwards [hzero_slice] with u₁ hu₁
      simp [hu₁]
    rw [integral_congr_ae hsq_slice, integral_zero]
  have htotal_zero : ∫ p, ‖h' p‖ ^ 2 ∂(μ₀.prod μ₀) = 0 := by
    rw [integral_prod _ hh'_sq, integral_congr_ae h_ae_int_zero, integral_zero]
  have hh'_sq_zero : (fun p => ‖h' p‖ ^ 2) =ᵐ[μ₀.prod μ₀] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hh'_sq).mp htotal_zero
  filter_upwards [hh_eq, hh'_sq_zero] with p hp hsq
  rw [hp]
  simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hsq ⊢
  exact hsq

/- ## Section 3: Constructive Spectrality Theorem -/

lemma star_exponentialCharacter (ξ x : Fin 2 → ℝ) :
    starRingEnd ℂ (exponentialCharacter ξ x) =
      Complex.exp (-(2 * Real.pi * Complex.I * (ξ 0 * x 0 + ξ 1 * x 1))) := by
  unfold exponentialCharacter
  rw [← Complex.exp_conj]
  congr 1
  simp [Fin.sum_univ_two, Complex.conj_ofReal, map_ofNat]

lemma star_mul_exponentialCharacter (ξ₁ ξ₂ x : Fin 2 → ℝ) :
    starRingEnd ℂ (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x =
      Complex.exp (2 * Real.pi * Complex.I * ((ξ₂ 0 - ξ₁ 0) * x 0 + (ξ₂ 1 - ξ₁ 1) * x 1)) := by
  rw [star_exponentialCharacter]
  unfold exponentialCharacter
  rw [← Complex.exp_add]
  congr 1
  simp only [Fin.sum_univ_two]
  push_cast
  ring

lemma spectral_orthogonality {N : ℕ}
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0)
    (hΩ_fin : volume (squareUnion (Finset.univ.image a)) ≠ ⊤) :
    let Ω := squareUnion (Finset.univ.image a)
    let Λ : Set (Fin 2 → ℝ) :=
      {ξ | ∃ (i : Fin N) (m : ℤ × ℤ), ξ 0 = (b i).1 + m.1 ∧ ξ 1 = (b i).2 + m.2}
    let e : (Fin 2 → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
      MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)
    ∀ ξ₁ ∈ Λ, ∀ ξ₂ ∈ Λ, ξ₁ ≠ ξ₂ → ⟪e ξ₁, e ξ₂⟫_ℂ = 0 := by
  intro Ω Λ e ξ₁ hξ₁ ξ₂ hξ₂ hne
  rcases hξ₁ with ⟨i₁, m₁, hξ₁0, hξ₁1⟩
  rcases hξ₂ with ⟨i₂, m₂, hξ₂0, hξ₂1⟩
  have hinner : ⟪e ξ₁, e ξ₂⟫_ℂ =
      ∫ x in Ω, starRingEnd ℂ (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x := by
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ₁),
      MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ₂)] with x hx₁ hx₂
    rw [hx₁, hx₂, RCLike.inner_apply']
  rw [hinner]
  set d0 : ℝ := ξ₂ 0 - ξ₁ 0
  set d1 : ℝ := ξ₂ 1 - ξ₁ 1
  set g : (Fin 2 → ℝ) → ℂ := fun x =>
    Complex.exp (2 * Real.pi * Complex.I * (d0 * x 0 + d1 * x 1))
  have hg_eq : ∀ x, starRingEnd ℂ (exponentialCharacter ξ₁ x) * exponentialCharacter ξ₂ x = g x := by
    intro x
    rw [star_mul_exponentialCharacter]
    dsimp only [g, d0, d1]
    push_cast
    rfl
  simp_rw [hg_eq]
  have hg_int : ∀ a' ∈ Finset.univ.image a, IntegrableOn g (unitSquare a') volume := by
    intro a' _
    have hfin : volume (unitSquare a') ≠ ⊤ := by rw [volume_unitSquare]; exact ENNReal.one_ne_top
    have hcont : Continuous g := by continuity
    refine (integrableOn_const hfin (C := (1 : ℝ))).mono' hcont.aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    have := norm_exp_I_mul_real (d0 * x 0 + d1 * x 1)
    have hgx : ‖g x‖ = 1 := by
      convert this using 2; push_cast; ring
    rw [hgx]
  have hsplit_union : ∫ x in Ω, g x = ∑ k : Fin N, ∫ x in unitSquare (a k), g x := by
    change ∫ x in ⋃ a' ∈ Finset.univ.image a, unitSquare a', g x = _
    rw [integral_biUnion_finset (Finset.univ.image a) (fun a' _ => measurableSet_unitSquare a')
      (fun a₁ _ a₂ _ hab => disjoint_unitSquare hab) hg_int]
    exact Finset.sum_image (fun k₁ _ k₂ _ h => ha h)
  have hterm : ∀ k : Fin N, ∫ x in unitSquare (a k), g x =
      Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) *
      ((∫ u₀, Complex.exp (2 * Real.pi * Complex.I * d0 * u₀) ∂μ₀) *
       (∫ u₁, Complex.exp (2 * Real.pi * Complex.I * d1 * u₁) ∂μ₀)) := by
    intro k
    rw [setIntegral_unitSquare]
    have hfac : ∀ p : ℝ × ℝ,
        g ![(a k).1 + p.1, (a k).2 + p.2] =
        Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) *
        (Complex.exp (2 * Real.pi * Complex.I * d0 * p.1) *
         Complex.exp (2 * Real.pi * Complex.I * d1 * p.2)) := by
      intro p
      dsimp only [g]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
    simp_rw [hfac, integral_const_mul]
    congr 1
    exact integral_prod_mul (μ := μ₀) (ν := μ₀)
      (fun u₀ => Complex.exp (2 * Real.pi * Complex.I * d0 * u₀))
      (fun u₁ => Complex.exp (2 * Real.pi * Complex.I * d1 * u₁))
  rw [hsplit_union]
  simp_rw [hterm, ← Finset.sum_mul]
  by_cases hi : i₁ = i₂
  · subst hi
    have hm_ne : m₁ ≠ m₂ := by
      intro hmeq
      apply hne
      ext r
      fin_cases r <;> simp [hξ₁0, hξ₁1, hξ₂0, hξ₂1, hmeq]
    have hd0 : d0 = ((m₂.1 - m₁.1 : ℤ) : ℝ) := by
      dsimp only [d0]; rw [hξ₁0, hξ₂0]; push_cast; ring
    have hd1 : d1 = ((m₂.2 - m₁.2 : ℤ) : ℝ) := by
      dsimp only [d1]; rw [hξ₁1, hξ₂1]; push_cast; ring
    have hcases : m₂.1 - m₁.1 ≠ 0 ∨ m₂.2 - m₁.2 ≠ 0 := by
      by_contra hboth
      push Not at hboth
      apply hm_ne
      ext <;> omega
    rcases hcases with h0ne | h1ne
    · have hint0 : ∫ u₀, Complex.exp (2 * Real.pi * Complex.I * d0 * u₀) ∂μ₀ = 0 := by
        rw [hd0]
        simpa using integral_exp_two_pi_I_int_mul h0ne
      rw [hint0, zero_mul, mul_zero]
    · have hint1 : ∫ u₁, Complex.exp (2 * Real.pi * Complex.I * d1 * u₁) ∂μ₀ = 0 := by
        rw [hd1]
        simpa using integral_exp_two_pi_I_int_mul h1ne
      rw [hint1, mul_zero, mul_zero]
  · have hsum_zero :
        ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) = 0 := by
      have h_eq : ∀ k : Fin N,
          Complex.exp (2 * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2)) =
          Complex.exp (2 * Real.pi * Complex.I *
            (((b i₂).1 - (b i₁).1) * (a k).1 + ((b i₂).2 - (b i₁).2) * (a k).2)) := by
        intro k
        set n : ℤ := (m₂.1 - m₁.1) * (a k).1 + (m₂.2 - m₁.2) * (a k).2
        have hexp_eq :
            (2 : ℂ) * Real.pi * Complex.I * (d0 * (a k).1 + d1 * (a k).2) =
            2 * Real.pi * Complex.I *
              (((b i₂).1 - (b i₁).1) * (a k).1 + ((b i₂).2 - (b i₁).2) * (a k).2) +
            2 * Real.pi * Complex.I * n := by
          dsimp only [d0, d1, n]
          rw [hξ₁0, hξ₁1, hξ₂0, hξ₂1]
          push_cast
          ring
        rw [hexp_eq, Complex.exp_add, exp_two_pi_I_int n, mul_one]
      simp_rw [h_eq]
      exact h_orth i₁ i₂ hi
    rw [hsum_zero, zero_mul]

lemma fourier_matrix_left_inv {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (b : Fin N → ℝ × ℝ)
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0) :
    let U : Matrix (Fin N) (Fin N) ℂ := fun i k =>
      Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2)))
    let V : Matrix (Fin N) (Fin N) ℂ := fun k j => (N : ℂ)⁻¹ * starRingEnd ℂ (U j k)
    V * U = 1 := by
  intro U V
  refine mul_eq_one_comm.mp ?_
  ext i j
  simp only [Matrix.mul_apply, Matrix.one_apply]
  have hterm : ∀ k : Fin N,
      U i k * V k j =
      (N : ℂ)⁻¹ * Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) := by
    intro k
    dsimp only [U, V]
    rw [mul_left_comm, ← Complex.exp_conj, ← Complex.exp_add]
    congr 2
    simp only [map_neg, map_mul, map_add, Complex.conj_ofReal, Complex.conj_I,
      map_ofNat, map_intCast]
    ring
  simp_rw [hterm, ← Finset.mul_sum]
  split_ifs with hij
  · subst hij
    simp only [sub_self, zero_mul, add_zero, mul_zero, Complex.exp_zero, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
    exact inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hN.ne')
  · rw [h_orth i j hij, mul_zero]

lemma fourier_branch_ae_zero {N : ℕ}
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (hΩ_fin : volume (squareUnion (Finset.univ.image a)) ≠ ⊤)
    (f : Lp ℂ 2 (volume.restrict (squareUnion (Finset.univ.image a))))
    (hf_inner : ∀ (i : Fin N) (m : ℤ × ℤ),
      ⟪MemLp.toLp (exponentialCharacter ![(b i).1 + m.1, (b i).2 + m.2])
        (exponentialCharacter_memLp hΩ_fin _), f⟫_ℂ = 0)
    (i : Fin N) :
    (fun p : ℝ × ℝ =>
      ∑ k : Fin N,
        Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2))) *
          (f : (Fin 2 → ℝ) → ℂ) ![(a k).1 + p.1, (a k).2 + p.2]) =ᵐ[μ₀.prod μ₀] 0 := by
  let A : Finset (ℤ × ℤ) := Finset.univ.image a
  let Ω : Set (Fin 2 → ℝ) := squareUnion A
  let F : (Fin 2 → ℝ) → ℂ := ⇑f
  let Fk : Fin N → ℝ × ℝ → ℂ := fun k p => F ![(a k).1 + p.1, (a k).2 + p.2]
  let uik : Fin N → ℂ := fun k =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2)))
  have hF_Lp : MemLp F 2 (volume.restrict Ω) := Lp.memLp f
  have hFk_Lp : ∀ k : Fin N, MemLp (Fk k) 2 (μ₀.prod μ₀) := by
    intro k
    have hsub : unitSquare (a k) ⊆ Ω :=
      Set.subset_biUnion_of_mem (Finset.mem_image_of_mem a (Finset.mem_univ k))
    exact memLp_comp_shiftMap (hF_Lp.mono_measure (Measure.restrict_mono hsub le_rfl))
  have hsum_Lp : MemLp (fun p : ℝ × ℝ => ∑ k : Fin N, uik k * Fk k p) 2 (μ₀.prod μ₀) :=
    memLp_finsetSum Finset.univ fun k _ => (hFk_Lp k).const_mul (uik k)
  set phase : ℝ × ℝ → ℂ := fun p =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * p.1 + (b i).2 * p.2)))
  have hphase_norm : ∀ p : ℝ × ℝ, ‖phase p‖ = 1 := by
    intro p
    dsimp only [phase]
    convert norm_exp_neg_I_mul_real ((b i).1 * p.1 + (b i).2 * p.2) using 2
    push_cast; ring
  have hphase_cont : Continuous phase := by continuity
  set hi : ℝ × ℝ → ℂ := fun p => phase p * ∑ k : Fin N, uik k * Fk k p
  have hhi_Lp : MemLp hi 2 (μ₀.prod μ₀) := by
    have hasm : AEStronglyMeasurable hi (μ₀.prod μ₀) :=
      hphase_cont.aestronglyMeasurable.mul hsum_Lp.aestronglyMeasurable
    refine (memLp_two_iff_integrable_sq_norm hasm).mpr ?_
    have hsum_sq : Integrable (fun p => ‖∑ k : Fin N, uik k * Fk k p‖ ^ 2) (μ₀.prod μ₀) :=
      (memLp_two_iff_integrable_sq_norm hsum_Lp.aestronglyMeasurable).mp hsum_Lp
    refine hsum_sq.congr (ae_of_all _ fun p => ?_)
    dsimp only [hi]
    rw [norm_mul, hphase_norm p, one_mul]
  have hhi_fourier : ∀ m : ℤ × ℤ,
      ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) * hi p
        ∂(μ₀.prod μ₀) = 0 := by
    intro m
    set ξ : Fin 2 → ℝ := ![(b i).1 + m.1, (b i).2 + m.2]
    have h0 := hf_inner i m
    have hinner_eq : ⟪MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ), f⟫_ℂ =
        ∫ x in Ω, starRingEnd ℂ (exponentialCharacter ξ x) * F x := by
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ)] with x hx
      rw [hx, RCLike.inner_apply']
    rw [hinner_eq] at h0
    have hint_Ω : IntegrableOn (fun x => starRingEnd ℂ (exponentialCharacter ξ x) * F x) Ω volume := by
      have := L2.integrable_inner (𝕜 := ℂ)
        (MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)) f
      refine this.congr ?_
      filter_upwards [MemLp.coeFn_toLp (exponentialCharacter_memLp hΩ_fin ξ)] with x hx
      rw [hx, RCLike.inner_apply']
    have hsplit : ∫ x in Ω, starRingEnd ℂ (exponentialCharacter ξ x) * F x =
        ∑ k : Fin N, ∫ x in unitSquare (a k), starRingEnd ℂ (exponentialCharacter ξ x) * F x := by
      change ∫ x in ⋃ a' ∈ A, unitSquare a', _ = _
      rw [integral_biUnion_finset A (fun a' _ => measurableSet_unitSquare a')
        (fun a₁ _ a₂ _ hab => disjoint_unitSquare hab)
        (fun a' ha' => hint_Ω.mono_set (Set.subset_biUnion_of_mem ha'))]
      exact Finset.sum_image (fun k₁ _ k₂ _ h => ha h)
    rw [hsplit] at h0
    have hterm_k : ∀ k : Fin N,
        ∫ x in unitSquare (a k), starRingEnd ℂ (exponentialCharacter ξ x) * F x =
        ∫ p, Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
          (phase p * (uik k * Fk k p)) ∂(μ₀.prod μ₀) := by
      intro k
      rw [setIntegral_unitSquare]
      congr 1 with p
      rw [star_exponentialCharacter]
      dsimp only [ξ, phase, uik, Fk]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
      rw [← mul_assoc, ← mul_assoc, ← Complex.exp_add, ← Complex.exp_add]
      congr 1
      set n : ℤ := -(m.1 * (a k).1 + m.2 * (a k).2)
      have hadd :
          -((2 : ℂ) * Real.pi * Complex.I *
            ((((b i).1 + (m.1 : ℝ) : ℝ) : ℂ) * (((a k).1 + p.1 : ℝ) : ℂ) +
             (((b i).2 + (m.2 : ℝ) : ℝ) : ℂ) * (((a k).2 + p.2 : ℝ) : ℂ))) =
          (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2)) +
           -(2 * Real.pi * Complex.I * ((b i).1 * p.1 + (b i).2 * p.2)) +
           -(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2))) +
          2 * Real.pi * Complex.I * n := by
        dsimp only [n]; push_cast; ring
      rw [hadd, Complex.exp_add, exp_two_pi_I_int n, mul_one]
    simp_rw [hterm_k] at h0
    have hint_k : ∀ k : Fin N, Integrable (fun p : ℝ × ℝ =>
        Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
          (phase p * (uik k * Fk k p))) (μ₀.prod μ₀) := by
      intro k
      have hFk_int : Integrable (Fk k) (μ₀.prod μ₀) := (hFk_Lp k).integrable one_le_two
      have hcont_m : Continuous (fun p : ℝ × ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            phase p * uik k) := by
        have : Continuous (fun p : ℝ × ℝ =>
            Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2)))) := by continuity
        exact (this.mul hphase_cont).mul continuous_const
      have hnorm_k : ∀ p : ℝ × ℝ,
          ‖Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            (phase p * (uik k * Fk k p))‖ = ‖Fk k p‖ := by
        intro p
        rw [norm_mul, norm_mul, norm_mul, hphase_norm p]
        have h1 : ‖Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2)))‖ = 1 := by
          convert norm_exp_neg_I_mul_real ((m.1 : ℝ) * p.1 + (m.2 : ℝ) * p.2) using 2
          push_cast; ring
        have h3 : ‖uik k‖ = 1 := by
          dsimp only [uik]
          convert norm_exp_neg_I_mul_real ((b i).1 * (a k).1 + (b i).2 * (a k).2) using 2
          push_cast; ring
        rw [h1, h3, one_mul, one_mul, one_mul]
      refine hFk_int.norm.mono' ?_ (ae_of_all _ fun p => (hnorm_k p).le)
      have hrew : (fun p : ℝ × ℝ =>
          Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            (phase p * (uik k * Fk k p))) =
          fun p => (Complex.exp (-(2 * Real.pi * Complex.I * (m.1 * p.1 + m.2 * p.2))) *
            phase p * uik k) * Fk k p := by
        ext p; ring
      rw [hrew]
      exact hcont_m.aestronglyMeasurable.mul hFk_int.aestronglyMeasurable
    rw [← integral_finsetSum Finset.univ (fun k _ => hint_k k)] at h0
    rw [← h0]
    congr 1 with p
    dsimp only [hi]
    rw [Finset.mul_sum, Finset.mul_sum]
  have hhi_ae : hi =ᵐ[μ₀.prod μ₀] 0 := ae_eq_zero_of_fourier_prod_eq_zero hhi_Lp hhi_fourier
  filter_upwards [hhi_ae] with p hp
  simp only [Pi.zero_apply] at hp ⊢
  exact (mul_eq_zero.mp hp).resolve_left (Complex.exp_ne_zero _)

lemma spectral_completeness {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0)
    (hΩ_fin : volume (squareUnion (Finset.univ.image a)) ≠ ⊤) :
    let Ω := squareUnion (Finset.univ.image a)
    let Λ : Set (Fin 2 → ℝ) :=
      {ξ | ∃ (i : Fin N) (m : ℤ × ℤ), ξ 0 = (b i).1 + m.1 ∧ ξ 1 = (b i).2 + m.2}
    let e : (Fin 2 → ℝ) → Lp ℂ 2 (volume.restrict Ω) := fun ξ =>
      MemLp.toLp (exponentialCharacter ξ) (exponentialCharacter_memLp hΩ_fin ξ)
    Submodule.topologicalClosure (Submodule.span ℂ (Set.range fun (ξ : Λ) => e ξ.1)) = ⊤ := by
  intro Ω Λ e
  set K : Submodule ℂ (Lp ℂ 2 (volume.restrict Ω)) :=
    (Submodule.span ℂ (Set.range fun (ξ : Λ) => e ξ.1)).topologicalClosure
  have : CompleteSpace K := (Submodule.isClosed_topologicalClosure _).completeSpace_coe
  rw [← Submodule.orthogonal_eq_bot_iff, Submodule.eq_bot_iff]
  intro f hf_orth
  have hf_inner : ∀ (i : Fin N) (m : ℤ × ℤ),
      ⟪e ![(b i).1 + m.1, (b i).2 + m.2], f⟫_ℂ = 0 := by
    intro i m
    set ξ : Fin 2 → ℝ := ![(b i).1 + m.1, (b i).2 + m.2]
    have hξ : ξ ∈ Λ := ⟨i, m, by simp [ξ], by simp [ξ]⟩
    have hmem : e ξ ∈ K :=
      Submodule.le_topologicalClosure _ (Submodule.subset_span ⟨⟨ξ, hξ⟩, rfl⟩)
    exact (Submodule.mem_orthogonal K f).mp hf_orth (e ξ) hmem
  set F : (Fin 2 → ℝ) → ℂ := ⇑f
  set Fk : Fin N → ℝ × ℝ → ℂ := fun k p => F ![(a k).1 + p.1, (a k).2 + p.2]
  set U : Matrix (Fin N) (Fin N) ℂ := fun i k =>
    Complex.exp (-(2 * Real.pi * Complex.I * ((b i).1 * (a k).1 + (b i).2 * (a k).2)))
  set V : Matrix (Fin N) (Fin N) ℂ := fun k j => (N : ℂ)⁻¹ * starRingEnd ℂ (U j k)
  have hVU : V * U = 1 := fourier_matrix_left_inv hN a b h_orth
  have hhi_zero : ∀ i : Fin N,
      (fun p : ℝ × ℝ => ∑ k : Fin N, U i k * Fk k p) =ᵐ[μ₀.prod μ₀] 0 :=
    fun i => fourier_branch_ae_zero a ha b hΩ_fin f hf_inner i
  have hFk_zero : ∀ k : Fin N, Fk k =ᵐ[μ₀.prod μ₀] 0 := by
    have hall : ∀ᵐ p ∂(μ₀.prod μ₀), ∀ i : Fin N, (U.mulVec (fun k => Fk k p)) i = 0 := by
      filter_upwards [ae_all_iff.mpr hhi_zero] with p hp i
      simpa [Matrix.mulVec, dotProduct] using hp i
    intro k
    filter_upwards [hall] with p hp
    have hvec : U.mulVec (fun r => Fk r p) = 0 := funext hp
    have hident : (fun r => Fk r p) = 0 := by
      calc (fun r => Fk r p)
          = (1 : Matrix (Fin N) (Fin N) ℂ).mulVec (fun r => Fk r p) := (Matrix.one_mulVec _).symm
        _ = (V * U).mulVec (fun r => Fk r p) := by rw [hVU]
        _ = V.mulVec (U.mulVec (fun r => Fk r p)) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = V.mulVec 0 := by rw [hvec]
        _ = 0 := Matrix.mulVec_zero _
    exact congr_fun hident k
  have hF_Lp : MemLp F 2 (volume.restrict Ω) := Lp.memLp f
  have hF_sq_int : Integrable (fun x => ‖F x‖ ^ 2) (volume.restrict Ω) :=
    (memLp_two_iff_integrable_sq_norm hF_Lp.aestronglyMeasurable).mp hF_Lp
  have hF_total_zero : ∫ x in Ω, ‖F x‖ ^ 2 = 0 := by
    change ∫ x in ⋃ a' ∈ Finset.univ.image a, unitSquare a', ‖F x‖ ^ 2 = 0
    rw [integral_biUnion_finset (Finset.univ.image a) (fun a' _ => measurableSet_unitSquare a')
      (fun a₁ _ a₂ _ hab => disjoint_unitSquare hab)
      (fun a' ha' => IntegrableOn.mono_set hF_sq_int (Set.subset_biUnion_of_mem ha'))]
    rw [Finset.sum_image (fun k₁ _ k₂ _ h => ha h)]
    refine Finset.sum_eq_zero fun k _ => ?_
    rw [setIntegral_unitSquare]
    have : (fun p : ℝ × ℝ => ‖Fk k p‖ ^ 2) =ᵐ[μ₀.prod μ₀] fun _ => 0 := by
      filter_upwards [hFk_zero k] with p hp
      simp [hp]
    rw [integral_congr_ae this, integral_zero]
  have hF_ae_sq : (fun x => ‖F x‖ ^ 2) =ᵐ[volume.restrict Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hF_sq_int).mp
      hF_total_zero
  have hF_ae_zero : F =ᵐ[volume.restrict Ω] 0 := by
    filter_upwards [hF_ae_sq] with x hx
    simp only [Pi.zero_apply, sq_eq_zero_iff, norm_eq_zero] at hx ⊢
    exact hx
  refine Lp.ext ?_
  exact hF_ae_zero.trans (Lp.coeFn_zero ℂ 2 (volume.restrict Ω)).symm

lemma isSpectral_squareUnion {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (hb_mod : ∀ i j : Fin N, i ≠ j →
      ¬ (∃ m : ℤ × ℤ, (b i).1 - (b j).1 = m.1 ∧ (b i).2 - (b j).2 = m.2))
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0) :
    isSpectral (squareUnion (Finset.univ.image a)) := by
  have _ := hb_mod
  set A : Finset (ℤ × ℤ) := Finset.univ.image a
  have hA_nonempty : A.Nonempty := ⟨a ⟨0, hN⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  have hΩ_meas : MeasurableSet (squareUnion A) := measurableSet_squareUnion A
  have hΩ_pos : 0 < volume (squareUnion A) := pos_volume_squareUnion hA_nonempty
  have hΩ_fin : volume (squareUnion A) ≠ ⊤ := volume_squareUnion_ne_top A
  let Λ : Set (Fin 2 → ℝ) :=
    {ξ | ∃ (i : Fin N) (m : ℤ × ℤ), ξ 0 = (b i).1 + m.1 ∧ ξ 1 = (b i).2 + m.2}
  exact ⟨Λ, hΩ_meas.nullMeasurableSet, hΩ_pos, hΩ_fin,
    spectral_orthogonality a ha b h_orth hΩ_fin,
    spectral_completeness hN a ha b h_orth hΩ_fin⟩

/- ## Section 4: Continuous-to-Discrete Tiling Reduction -/

/-- A finite subset `A ⊆ ℤ × ℤ` tiles `ℤ × ℤ` by translation if there is a translation set
`S ⊆ ℤ × ℤ` such that every `z ∈ ℤ × ℤ` has a unique representation `a + s = z` with
`a ∈ A` and `s ∈ S`. -/
def DiscreteTiles (A : Finset (ℤ × ℤ)) : Prop :=
  ∃ S : Set (ℤ × ℤ), ∀ z : ℤ × ℤ, ∃! p : {a // a ∈ A} × S,
    (p.1.1.1 + p.2.1.1, p.1.1.2 + p.2.1.2) = z

lemma int_mem_Ico_iff_eq_ceil (r : ℝ) (s : ℤ) :
    (r ≤ (s : ℝ) ∧ (s : ℝ) < r + 1) ↔ s = ⌈r⌉ := by
  constructor
  · rintro ⟨h1, h2⟩
    have hle : ⌈r⌉ ≤ s := Int.ceil_le.mpr h1
    have hlt_real : (s : ℝ) < ((⌈r⌉ + 1 : ℤ) : ℝ) := by
      push_cast
      linarith [Int.le_ceil r]
    have hlt : s < ⌈r⌉ + 1 := by exact_mod_cast hlt_real
    omega
  · rintro rfl
    exact ⟨Int.le_ceil r, Int.ceil_lt_add_one r⟩

lemma discreteTiling_of_tilesByTranslation {A : Finset (ℤ × ℤ)} (hA : A.Nonempty)
    (hT : tilesByTranslation (squareUnion A)) :
    DiscreteTiles A := by
  rcases hT with ⟨T, hT_cnt, h_cov, h_ov⟩
  set Ω := squareUnion A
  set E_cov : Set (Fin 2 → ℝ) := Set.univ \ ⋃ t ∈ T, translateSet Ω t
  set P : Set ((Fin 2 → ℝ) × (Fin 2 → ℝ)) := {p | p.1 ∈ T ∧ p.2 ∈ T ∧ p.1 ≠ p.2}
  have hP_sub : P ⊆ T ×ˢ T := fun p hp => ⟨hp.1, hp.2.1⟩
  have hP_cnt : P.Countable := (hT_cnt.prod hT_cnt).mono hP_sub
  set E_ov : Set (Fin 2 → ℝ) := ⋃ p ∈ P, (translateSet Ω p.1 ∩ translateSet Ω p.2)
  have hE_ov_zero : volume E_ov = 0 := by
    refine (measure_biUnion_null_iff hP_cnt).mpr ?_
    rintro ⟨t₁, t₂⟩ ⟨ht₁, ht₂, hne⟩
    exact h_ov ht₁ ht₂ hne
  set E_raw : Set (Fin 2 → ℝ) := E_cov ∪ E_ov
  have hE_raw_zero : volume E_raw = 0 :=
    measure_union_null h_cov hE_ov_zero
  set E_bad : Set (Fin 2 → ℝ) := ⋃ m : ℤ × ℤ, (fun u => intVec m + u) ⁻¹' E_raw
  have hE_bad_zero : volume E_bad = 0 := by
    refine measure_iUnion_null fun m => ?_
    have hmp := measurePreserving_add_left (volume : Measure (Fin 2 → ℝ)) (intVec m)
    rw [hmp.measure_preimage_emb (MeasurableEquiv.addLeft (intVec m)).measurableEmbedding]
    exact hE_raw_zero
  have hne_good : (unitSquare (0, 0) \ E_bad).Nonempty := by
    by_contra hemp
    rw [Set.not_nonempty_iff_eq_empty, Set.sdiff_eq_empty] at hemp
    have hle : volume (unitSquare (0, 0)) ≤ volume E_bad := measure_mono hemp
    rw [volume_unitSquare, hE_bad_zero] at hle
    exact not_le_of_gt zero_lt_one hle
  rcases hne_good with ⟨u, _, hu_not_bad⟩
  have hu_good : ∀ z : ℤ × ℤ, intVec z + u ∉ E_raw := by
    intro z hz
    apply hu_not_bad
    exact Set.mem_iUnion.mpr ⟨z, hz⟩
  let φ : (Fin 2 → ℝ) → ℤ × ℤ := fun t => (⌈t 0 - u 0⌉, ⌈t 1 - u 1⌉)
  have hmem_iff : ∀ (z a : ℤ × ℤ) (t : Fin 2 → ℝ),
      intVec z + u - t ∈ unitSquare a ↔ (a.1 + (φ t).1, a.2 + (φ t).2) = z := by
    rintro ⟨z1, z2⟩ a t
    simp only [unitSquare, Set.mem_ofPred_eq, Pi.sub_apply, Pi.add_apply, intVec_zero, intVec_one,
      φ, Prod.mk.injEq]
    have h0 : ((a.1 : ℝ) ≤ z1 + u 0 - t 0 ∧ z1 + u 0 - t 0 < (a.1 : ℝ) + 1) ↔
        a.1 + ⌈t 0 - u 0⌉ = z1 := by
      have hrew : ((a.1 : ℝ) ≤ z1 + u 0 - t 0 ∧ z1 + u 0 - t 0 < (a.1 : ℝ) + 1) ↔
          (t 0 - u 0 ≤ ((z1 - a.1 : ℤ) : ℝ) ∧ ((z1 - a.1 : ℤ) : ℝ) < (t 0 - u 0) + 1) := by
        push_cast; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hrew, int_mem_Ico_iff_eq_ceil]
      omega
    have h1 : ((a.2 : ℝ) ≤ z2 + u 1 - t 1 ∧ z2 + u 1 - t 1 < (a.2 : ℝ) + 1) ↔
        a.2 + ⌈t 1 - u 1⌉ = z2 := by
      have hrew : ((a.2 : ℝ) ≤ z2 + u 1 - t 1 ∧ z2 + u 1 - t 1 < (a.2 : ℝ) + 1) ↔
          (t 1 - u 1 ≤ ((z2 - a.2 : ℤ) : ℝ) ∧ ((z2 - a.2 : ℤ) : ℝ) < (t 1 - u 1) + 1) := by
        push_cast; constructor <;> intro ⟨h1, h2⟩ <;> exact ⟨by linarith, by linarith⟩
      rw [hrew, int_mem_Ico_iff_eq_ceil]
      omega
    tauto
  have _ := hA
  refine ⟨φ '' T, fun z => ?_⟩
  have hz_cov : intVec z + u ∈ ⋃ t ∈ T, translateSet Ω t := by
    by_contra hncov
    exact hu_good z (Or.inl ⟨Set.mem_univ _, hncov⟩)
  rcases Set.mem_iUnion₂.mp hz_cov with ⟨t, htT, hzt⟩
  rcases Set.mem_iUnion₂.mp hzt with ⟨a, haA, hza⟩
  have hza_eq : (a.1 + (φ t).1, a.2 + (φ t).2) = z := (hmem_iff z a t).mp hza
  refine ⟨⟨⟨a, haA⟩, ⟨φ t, ⟨t, htT, rfl⟩⟩⟩, hza_eq, ?_⟩
  rintro ⟨⟨a', ha'A⟩, ⟨s', ⟨t', ht'T, rfl⟩⟩⟩ hz'_eq
  have hza' : intVec z + u - t' ∈ unitSquare a' := (hmem_iff z a' t').mpr hz'_eq
  have hzt' : intVec z + u ∈ translateSet Ω t' :=
    Set.mem_iUnion₂.mpr ⟨a', ha'A, hza'⟩
  have htt' : t' = t := by
    by_contra hne
    apply hu_good z
    refine Or.inr (Set.mem_iUnion₂.mpr ⟨(t', t), ?_, ⟨hzt', hzt⟩⟩)
    exact ⟨ht'T, htT, hne⟩
  subst htt'
  have haa' : a' = a := by
    have h1 : a'.1 + (φ t').1 = a.1 + (φ t').1 := by
      have := congr_arg Prod.fst (hz'_eq.trans hza_eq.symm); simpa using this
    have h2 : a'.2 + (φ t').2 = a.2 + (φ t').2 := by
      have := congr_arg Prod.snd (hz'_eq.trans hza_eq.symm); simpa using this
    ext <;> omega
  subst haa'
  rfl

/- ## Section 5: Master Refutation Corollary -/

/-- If `a : Fin N → ℤ × ℤ` (`0 < N`, injective) and `b : Fin N → ℝ × ℝ` form a discrete
spectral pair whose image `A = Finset.univ.image a` does not tile `ℤ × ℤ` by translation,
then 2D Fuglede's conjecture (`FugledeConjectureFor 2`) is false. -/
lemma not_fugledeConjectureFor_two_of_discrete {N : ℕ} (hN : 0 < N)
    (a : Fin N → ℤ × ℤ) (ha : Function.Injective a)
    (b : Fin N → ℝ × ℝ)
    (hb_mod : ∀ i j : Fin N, i ≠ j →
      ¬ (∃ m : ℤ × ℤ, (b i).1 - (b j).1 = m.1 ∧ (b i).2 - (b j).2 = m.2))
    (h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ k : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a k).1 + ((b j).2 - (b i).2) * (a k).2)) = 0)
    (h_not_tile : ¬ DiscreteTiles (Finset.univ.image a)) :
    ¬ FugledeConjectureFor 2 := by
  intro hFug
  set A : Finset (ℤ × ℤ) := Finset.univ.image a
  have hA : A.Nonempty := ⟨a ⟨0, hN⟩, Finset.mem_image_of_mem a (Finset.mem_univ _)⟩
  have h_spec : isSpectral (squareUnion A) := isSpectral_squareUnion hN a ha b hb_mod h_orth
  have h_tile : tilesByTranslation (squareUnion A) :=
    (hFug (squareUnion A) (isBounded_squareUnion A) (measurableSet_squareUnion A)
      (pos_volume_squareUnion hA)).mp h_spec
  exact h_not_tile (discreteTiling_of_tilesByTranslation hA h_tile)

end FugledeDim2.Bridge


/-
# Finite spectral non-tiling counterexample in `ZMod 60 × ZMod 12`

Formalization of Section 4 of Tao Zhang, *Both directions of Fuglede's conjecture fail in
dimension two* (`arXiv:2607.15632`).

We construct explicit 60-element sets `A_plus, Λ_plus : Finset (ZMod 60 × ZMod 12)` such that
`Λ_plus` is an orthogonal spectrum of `A_plus` (`Λ_plus_orth`), while `A_plus` does not tile
`ZMod 60 × ZMod 12` by translation (`A_plus_not_tiles`).
-/

namespace FugledeDim2.Finite

open scoped Matrix BigOperators

/- ### Group abbreviations and seed sets in `ZMod 12 × ZMod 12` -/

abbrev G60_12 := ZMod 60 × ZMod 12
abbrev H12 := ZMod 12 × ZMod 12
abbrev K12_5 := H12 × ZMod 5

/-- Seed function `f : ZMod 12 → ZMod 12` with values `(0,5,0,7,9,2,10,4,7,8,10,10)`. -/
def f (y : ZMod 12) : ZMod 12 :=
  match y.val with
  | 0 => 0
  | 1 => 5
  | 2 => 0
  | 3 => 7
  | 4 => 9
  | 5 => 2
  | 6 => 10
  | 7 => 4
  | 8 => 7
  | 9 => 8
  | 10 => 10
  | _ => 10

/-- Graph `E = {(f(y), y) : y ∈ ZMod 12}` in `ZMod 12 × ZMod 12`. -/
def E : Finset H12 :=
  Finset.univ.image (fun y : ZMod 12 => (f y, y))

/-- Vertical subgroup `V₀ = {(0, k) : k ∈ ZMod 12}`. -/
def V₀ : Finset H12 :=
  Finset.univ.image (fun k : ZMod 12 => ((0 : ZMod 12), k))

/-- Diagonal subgroup `V₁ = {(k, k) : k ∈ ZMod 12}`. -/
def V₁ : Finset H12 :=
  Finset.univ.image (fun k : ZMod 12 => (k, k))

/-- Subgroup `H₀ = ⟨(4, 2)⟩ ⊆ ZMod 12 × ZMod 12` of order 6. -/
def H₀ : Finset H12 :=
  Finset.univ.image (fun k : ZMod 6 => (((4 * k.val : ℕ) : ZMod 12), ((2 * k.val : ℕ) : ZMod 12)))

/-- Parametrization of `V₂ = H₀ ∪ ((1, 2) + H₀)` by `ZMod 6 × ZMod 2`. -/
def v2Param (p : ZMod 6 × ZMod 2) : H12 :=
  (((4 * p.1.val + p.2.val : ℕ) : ZMod 12), ((2 * p.1.val + 2 * p.2.val : ℕ) : ZMod 12))

/-- Third seed set `V₂ = H₀ ∪ ((1, 2) + H₀)`. -/
def V₂ : Finset H12 :=
  H₀ ∪ H₀.image (fun x => ((1 : ZMod 12), (2 : ZMod 12)) + x)

/-- Five-layer set `A_tilde = (V₀ × {0,1,2}) ∪ (V₁ × {4}) ∪ (V₂ × {3})`. -/
def A_tilde : Finset K12_5 :=
  (V₀ ×ˢ ({0, 1, 2} : Finset (ZMod 5))) ∪
  (V₁ ×ˢ ({4} : Finset (ZMod 5))) ∪
  (V₂ ×ˢ ({3} : Finset (ZMod 5)))

/-- Layer assignment `j(0) = j(1) = j(2) = V₀`, `j(3) = V₂`, `j(4) = V₁`. -/
def V_layer (t : ZMod 5) : Finset H12 :=
  match t.val with
  | 0 => V₀
  | 1 => V₀
  | 2 => V₀
  | 3 => V₂
  | _ => V₁

/- ### Chinese remainder isomorphisms `Φ` and `Ψ` -/

lemma mod12_mul_eq_zmod60 (c : ZMod 60) (hc : c * 12 = 0) (n : ℕ) :
    c * ((n % 12 : ℕ) : ZMod 60) = c * (n : ZMod 60) := by
  have hdiv : n = 12 * (n / 12) + n % 12 := (Nat.div_add_mod n 12).symm
  conv_rhs => rw [hdiv]
  push_cast
  calc
    c * ((n % 12 : ℕ) : ZMod 60)
      = 0 * ((n / 12 : ℕ) : ZMod 60) + c * ((n % 12 : ℕ) : ZMod 60) := by ring
    _ = (c * 12) * ((n / 12 : ℕ) : ZMod 60) + c * ((n % 12 : ℕ) : ZMod 60) := by rw [hc]
    _ = c * (12 * ((n / 12 : ℕ) : ZMod 60) + ((n % 12 : ℕ) : ZMod 60)) := by ring

lemma mod5_mul_eq_zmod60 (c : ZMod 60) (hc : c * 5 = 0) (n : ℕ) :
    c * ((n % 5 : ℕ) : ZMod 60) = c * (n : ZMod 60) := by
  have hdiv : n = 5 * (n / 5) + n % 5 := (Nat.div_add_mod n 5).symm
  conv_rhs => rw [hdiv]
  push_cast
  calc
    c * ((n % 5 : ℕ) : ZMod 60)
      = 0 * ((n / 5 : ℕ) : ZMod 60) + c * ((n % 5 : ℕ) : ZMod 60) := by ring
    _ = (c * 5) * ((n / 5 : ℕ) : ZMod 60) + c * ((n % 5 : ℕ) : ZMod 60) := by rw [hc]
    _ = c * (5 * ((n / 5 : ℕ) : ZMod 60) + ((n % 5 : ℕ) : ZMod 60)) := by ring

lemma val_castHom_12 (a : ZMod 60) :
    (ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) a).val = a.val % 12 := by
  have hcast : ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) a = (a.val : ZMod 12) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ a.val
  rw [hcast, ZMod.val_natCast]

lemma val_castHom_5 (a : ZMod 60) :
    (ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) a).val = a.val % 5 := by
  have hcast : ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) a = (a.val : ZMod 5) := by
    conv_lhs => rw [← ZMod.natCast_zmod_val a]
    exact map_natCast _ a.val
  rw [hcast, ZMod.val_natCast]

/-- Physical-space CRT isomorphism `Φ(x, y, t) = (25x + 36t, y)`. -/
def Φ : K12_5 ≃+ G60_12 where
  toFun p := (25 * (p.1.1.val : ZMod 60) + 36 * (p.2.val : ZMod 60), p.1.2)
  invFun q :=
    ((ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) q.1, q.2),
     ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) q.1)
  left_inv := by
    rintro ⟨⟨x, y⟩, t⟩
    apply Prod.ext
    · apply Prod.ext
      · simp only [map_add, map_mul, map_ofNat, map_natCast]
        have h25 : (25 : ZMod 12) = 1 := by decide
        have h36 : (36 : ZMod 12) = 0 := by decide
        rw [h25, h36, one_mul, zero_mul, add_zero, ZMod.natCast_zmod_val]
      · rfl
    · simp only [map_add, map_mul, map_ofNat, map_natCast]
      have h25 : (25 : ZMod 5) = 0 := by decide
      have h36 : (36 : ZMod 5) = 1 := by decide
      rw [h25, h36, zero_mul, one_mul, zero_add, ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · simp only
      rw [val_castHom_12, val_castHom_5]
      rw [mod12_mul_eq_zmod60 25 (by decide), mod5_mul_eq_zmod60 36 (by decide)]
      rw [ZMod.natCast_zmod_val]
      have h61 : (25 : ZMod 60) + 36 = 1 := by decide
      calc
        25 * a + 36 * a = (25 + 36) * a := by ring
        _ = 1 * a := by rw [h61]
        _ = a := one_mul a
    · rfl
  map_add' := by
    rintro ⟨⟨x₁, y₁⟩, t₁⟩ ⟨⟨x₂, y₂⟩, t₂⟩
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
      rw [mod12_mul_eq_zmod60 25 (by decide), mod5_mul_eq_zmod60 36 (by decide)]
      push_cast
      ring
    · rfl

/-- Frequency-space (dual) CRT isomorphism `Ψ(u, v, r) = (5u + 12r, v)`. -/
def Ψ : K12_5 ≃+ G60_12 where
  toFun p := (5 * (p.1.1.val : ZMod 60) + 12 * (p.2.val : ZMod 60), p.1.2)
  invFun q :=
    ((5 * ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) q.1, q.2),
     3 * ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) q.1)
  left_inv := by
    rintro ⟨⟨u, v⟩, r⟩
    apply Prod.ext
    · apply Prod.ext
      · simp only [map_add, map_mul, map_ofNat, map_natCast]
        have h25 : (5 : ZMod 12) * 5 = 1 := by decide
        have h60 : (5 : ZMod 12) * 12 = 0 := by decide
        calc
          5 * (5 * (u.val : ZMod 12) + 12 * (r.val : ZMod 12))
            = (5 * 5) * (u.val : ZMod 12) + (5 * 12) * (r.val : ZMod 12) := by ring
          _ = 1 * (u.val : ZMod 12) + 0 * (r.val : ZMod 12) := by rw [h25, h60]
          _ = u := by rw [one_mul, zero_mul, add_zero, ZMod.natCast_zmod_val]
      · rfl
    · simp only [map_add, map_mul, map_ofNat, map_natCast]
      have h15 : (3 : ZMod 5) * 5 = 0 := by decide
      have h36 : (3 : ZMod 5) * 12 = 1 := by decide
      calc
        3 * (5 * (u.val : ZMod 5) + 12 * (r.val : ZMod 5))
          = (3 * 5) * (u.val : ZMod 5) + (3 * 12) * (r.val : ZMod 5) := by ring
        _ = 0 * (u.val : ZMod 5) + 1 * (r.val : ZMod 5) := by rw [h15, h36]
        _ = r := by rw [zero_mul, one_mul, zero_add, ZMod.natCast_zmod_val]
  right_inv := by
    rintro ⟨a, b⟩
    apply Prod.ext
    · simp only
      have h1 : (5 * ZMod.castHom (by decide : 12 ∣ 60) (ZMod 12) a).val = (5 * a.val) % 12 := by
        rw [ZMod.val_mul, val_castHom_12]
        have h5 : (5 : ZMod 12).val = 5 := rfl
        rw [h5, Nat.mul_mod_mod]
      have h2 : (3 * ZMod.castHom (by decide : 5 ∣ 60) (ZMod 5) a).val = (3 * a.val) % 5 := by
        rw [ZMod.val_mul, val_castHom_5]
        have h3 : (3 : ZMod 5).val = 3 := rfl
        rw [h3, Nat.mul_mod_mod]
      rw [h1, h2]
      rw [mod12_mul_eq_zmod60 5 (by decide), mod5_mul_eq_zmod60 12 (by decide)]
      push_cast
      rw [ZMod.natCast_zmod_val]
      have h61 : (5 : ZMod 60) * 5 + 12 * 3 = 1 := by decide
      calc
        5 * (5 * a) + 12 * (3 * a) = (5 * 5 + 12 * 3) * a := by ring
        _ = 1 * a := by rw [h61]
        _ = a := one_mul a
    · rfl
  map_add' := by
    rintro ⟨⟨u₁, v₁⟩, r₁⟩ ⟨⟨u₂, v₂⟩, r₂⟩
    apply Prod.ext
    · simp only [Prod.fst_add, Prod.snd_add, ZMod.val_add]
      rw [mod12_mul_eq_zmod60 5 (by decide), mod5_mul_eq_zmod60 12 (by decide)]
      push_cast
      ring
    · rfl

/-- The 60-point spectral non-tiling set `A_plus = Φ(A_tilde)` in `ZMod 60 × ZMod 12`. -/
def A_plus : Finset G60_12 :=
  A_tilde.image Φ

/-- The 60-point spectrum `Λ_plus = Ψ(E × ZMod 5)` in `ZMod 60 × ZMod 12`. -/
def Λ_plus : Finset G60_12 :=
  (E ×ˢ (Finset.univ : Finset (ZMod 5))).image Ψ

/- ### Cardinalities and layer decomposition -/

lemma E_card : E.card = 12 := by
  unfold E
  rw [Finset.card_image_of_injective]
  · simp
  · intro y₁ y₂ h
    exact congrArg Prod.snd h

lemma V₀_card : V₀.card = 12 := by
  unfold V₀
  rw [Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    exact congrArg Prod.snd h

lemma V₁_card : V₁.card = 12 := by
  unfold V₁
  rw [Finset.card_image_of_injective]
  · simp
  · intro k₁ k₂ h
    exact congrArg Prod.fst h

lemma v2Param_injective : Function.Injective v2Param := by
  intro p₁ p₂ h
  rcases p₁ with ⟨k₁, d₁⟩
  rcases p₂ with ⟨k₂, d₂⟩
  have hfin : ∀ a₁ a₂ : ZMod 6, ∀ b₁ b₂ : ZMod 2,
      v2Param (a₁, b₁) = v2Param (a₂, b₂) → (a₁, b₁) = (a₂, b₂) := by decide
  exact hfin k₁ k₂ d₁ d₂ h

lemma V₂_eq_image_v2Param : V₂ = Finset.univ.image v2Param := by
  ext ⟨x, y⟩
  revert x y
  decide

lemma V₂_card : V₂.card = 12 := by
  rw [V₂_eq_image_v2Param, Finset.card_image_of_injective _ v2Param_injective]
  simp

lemma V_layer_card (t : ZMod 5) : (V_layer t).card = 12 := by
  fin_cases t
  · exact V₀_card
  · exact V₀_card
  · exact V₀_card
  · exact V₂_card
  · exact V₁_card

lemma mem_A_tilde_iff (h : H12) (t : ZMod 5) :
    (h, t) ∈ A_tilde ↔ h ∈ V_layer t := by
  unfold A_tilde
  simp only [Finset.mem_union, Finset.mem_product, Finset.mem_insert, Finset.mem_singleton]
  fin_cases t
  · change ((h ∈ V₀ ∧ ((0 : ZMod 5) = 0 ∨ (0 : ZMod 5) = 1 ∨ (0 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (0 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (0 : ZMod 5) = 3) ↔ h ∈ V₀
    simp [show (0 : ZMod 5) ≠ 4 by decide, show (0 : ZMod 5) ≠ 3 by decide]
  · change ((h ∈ V₀ ∧ ((1 : ZMod 5) = 0 ∨ (1 : ZMod 5) = 1 ∨ (1 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (1 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (1 : ZMod 5) = 3) ↔ h ∈ V₀
    simp [show (1 : ZMod 5) ≠ 4 by decide, show (1 : ZMod 5) ≠ 3 by decide]
  · change ((h ∈ V₀ ∧ ((2 : ZMod 5) = 0 ∨ (2 : ZMod 5) = 1 ∨ (2 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (2 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (2 : ZMod 5) = 3) ↔ h ∈ V₀
    simp [show (2 : ZMod 5) ≠ 4 by decide, show (2 : ZMod 5) ≠ 3 by decide]
  · change ((h ∈ V₀ ∧ ((3 : ZMod 5) = 0 ∨ (3 : ZMod 5) = 1 ∨ (3 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (3 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (3 : ZMod 5) = 3) ↔ h ∈ V₂
    simp [show (3 : ZMod 5) ≠ 0 by decide, show (3 : ZMod 5) ≠ 1 by decide,
      show (3 : ZMod 5) ≠ 2 by decide, show (3 : ZMod 5) ≠ 4 by decide]
  · change ((h ∈ V₀ ∧ ((4 : ZMod 5) = 0 ∨ (4 : ZMod 5) = 1 ∨ (4 : ZMod 5) = 2)) ∨
        (h ∈ V₁ ∧ (4 : ZMod 5) = 4)) ∨ (h ∈ V₂ ∧ (4 : ZMod 5) = 3) ↔ h ∈ V₁
    simp [show (4 : ZMod 5) ≠ 0 by decide, show (4 : ZMod 5) ≠ 1 by decide,
      show (4 : ZMod 5) ≠ 2 by decide, show (4 : ZMod 5) ≠ 3 by decide]

lemma A_tilde_eq_biUnion :
    A_tilde = Finset.univ.biUnion (fun t : ZMod 5 => (V_layer t).image (fun h => (h, t))) := by
  ext ⟨⟨x, y⟩, t⟩
  simp [mem_A_tilde_iff]

lemma A_tilde_card : A_tilde.card = 60 := by
  rw [A_tilde_eq_biUnion, Finset.card_biUnion]
  · have hsum :
        ∑ t : ZMod 5, ((V_layer t).image (fun h => (h, t))).card = ∑ t : ZMod 5, (V_layer t).card := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.card_image_of_injective]
      intro a b hab
      exact congrArg Prod.fst hab
    rw [hsum]
    simp [V_layer_card]
  · intro t₁ _ t₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨h₁, _, rfl⟩
    rcases hp₂ with ⟨h₂, _, heq⟩
    exact hne (congrArg Prod.snd heq).symm

lemma A_plus_card : A_plus.card = 60 := by
  unfold A_plus
  rw [Finset.card_image_of_injective _ Φ.injective, A_tilde_card]

lemma Λ_plus_card : Λ_plus.card = 60 := by
  unfold Λ_plus
  rw [Finset.card_image_of_injective _ Ψ.injective, Finset.card_product, E_card]
  simp

/- ### Exponential character helpers and geometric sums -/

noncomputable def e (q : ℝ) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * q)

lemma e_add (x y : ℝ) : e (x + y) = e x * e y := by
  unfold e
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma e_zero : e 0 = 1 := by
  unfold e
  simp

lemma e_int (k : ℤ) : e (k : ℝ) = 1 := by
  unfold e
  have h : (2 : ℂ) * Real.pi * Complex.I * (k : ℂ) = (k : ℂ) * (2 * Real.pi * Complex.I) := by ring
  rw [Complex.ofReal_intCast, h]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma e_eq_of_sub_int (x y : ℝ) (k : ℤ) (h : x - y = k) : e x = e y := by
  have hx : x = y + k := by linarith
  rw [hx, e_add, e_int, mul_one]

lemma e_mul_nat (x : ℝ) (n : ℕ) : e ((n : ℝ) * x) = (e x) ^ n := by
  unfold e
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

lemma star_e (x : ℝ) : star (e x) = e (-x) := by
  unfold e
  rw [Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, Complex.ofReal_neg]
  ring

lemma sum_e_zmod_eq_zero {n : ℕ} [NeZero n] (k : ZMod n) (hk : k ≠ 0) :
    ∑ x : ZMod n, e (((k.val : ℝ) * (x.val : ℝ)) / (n : ℝ)) = 0 := by
  set z : ℂ := e ((k.val : ℝ) / (n : ℝ))
  have hn_pos : (0 : ℕ) < n := NeZero.pos n
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hterm : ∀ x : ZMod n, e (((k.val : ℝ) * (x.val : ℝ)) / (n : ℝ)) = z ^ x.val := by
    intro x
    have hmul : ((k.val : ℝ) * (x.val : ℝ)) / (n : ℝ) = (x.val : ℝ) * ((k.val : ℝ) / (n : ℝ)) := by
      ring
    rw [hmul, e_mul_nat]
  simp_rw [hterm]
  have hsum_range : ∑ x : ZMod n, z ^ x.val = ∑ i ∈ Finset.range n, z ^ i := by
    refine Finset.sum_bij (fun (x : ZMod n) _ => x.val) ?_ ?_ ?_ ?_
    · intro x _
      exact Finset.mem_range.mpr (ZMod.val_lt x)
    · intro x₁ _ x₂ _ hval
      exact ZMod.val_injective n hval
    · intro i hi
      refine ⟨(i : ZMod n), Finset.mem_univ _, ?_⟩
      exact ZMod.val_natCast_of_lt (Finset.mem_range.mp hi)
    · intro _ _
      rfl
  rw [hsum_range]
  have hzn : z ^ n = 1 := by
    rw [← e_mul_nat]
    have hmul : (n : ℝ) * ((k.val : ℝ) / (n : ℝ)) = ((k.val : ℤ) : ℝ) := by
      push_cast
      field_simp [hn_ne]
    rw [hmul, e_int]
  have hz_ne_one : z ≠ 1 := by
    intro hz1
    unfold z e at hz1
    rw [Complex.exp_eq_one_iff] at hz1
    rcases hz1 with ⟨m, hm⟩
    have h2piI : (2 : ℂ) * Real.pi * Complex.I ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hm' : (2 : ℂ) * Real.pi * Complex.I * (((k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) =
        (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by
      calc
        (2 : ℂ) * Real.pi * Complex.I * (((k.val : ℝ) / (n : ℝ) : ℝ) : ℂ)
          = (m : ℂ) * (2 * Real.pi * Complex.I) := hm
        _ = (2 : ℂ) * Real.pi * Complex.I * (m : ℂ) := by ring
    have hEqC : (((k.val : ℝ) / (n : ℝ) : ℝ) : ℂ) = (m : ℂ) := mul_left_cancel₀ h2piI hm'
    have hEqR : (k.val : ℝ) / (n : ℝ) = (m : ℝ) := by exact_mod_cast hEqC
    have hEqInt : (k.val : ℤ) = m * (n : ℤ) := by
      have hR : (k.val : ℝ) = (m : ℝ) * (n : ℝ) := by
        rwa [div_eq_iff hn_ne] at hEqR
      exact_mod_cast hR
    have hk_pos : 0 < k.val := by
      rcases Nat.eq_zero_or_pos k.val with h0 | hpos
      · exact False.elim (hk ((ZMod.val_eq_zero k).mp h0))
      · exact hpos
    have hk_lt : k.val < n := ZMod.val_lt k
    have hm_pos : 0 < m := by nlinarith
    have hm_lt : m < 1 := by nlinarith
    omega
  have hgeom : (z - 1) * ∑ i ∈ Finset.range n, z ^ i = z ^ n - 1 := by
    have := mul_geom_sum z n
    simpa [mul_comm] using this
  have hprod : (z - 1) * ∑ i ∈ Finset.range n, z ^ i = 0 := by
    rw [hgeom, hzn, sub_self]
  exact (mul_eq_zero.mp hprod).resolve_left (sub_ne_zero.mpr hz_ne_one)

/- ### Lemma 4.2: `E` is a spectrum of `V₀`, `V₁`, and `V₂` -/

noncomputable def dot12 (a b : H12) : ℝ :=
  ((a.1.val : ℝ) * (b.1.val : ℝ) + (a.2.val : ℝ) * (b.2.val : ℝ)) / 12

lemma e_dot12_congr (a₁ a₂ b : H12) :
    e (dot12 (a₂ - a₁) b) = e (dot12 a₂ b) * star (e (dot12 a₁ b)) := by
  rw [star_e, ← e_add]
  have h1 : (12 : ℤ) ∣ ((a₂.1 - a₁.1).val : ℤ) - ((a₂.1.val : ℤ) - (a₁.1.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; simp)
  have h2 : (12 : ℤ) ∣ ((a₂.2 - a₁.2).val : ℤ) - ((a₂.2.val : ℤ) - (a₁.2.val : ℤ)) :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; simp)
  rcases h1 with ⟨q₁, hq₁⟩
  rcases h2 with ⟨q₂, hq₂⟩
  refine e_eq_of_sub_int _ _ (q₁ * (b.1.val : ℤ) + q₂ * (b.2.val : ℤ)) ?_
  have hq₁R : (((a₂.1 - a₁.1).val : ℝ) - ((a₂.1.val : ℝ) - (a₁.1.val : ℝ))) = 12 * (q₁ : ℝ) := by
    exact_mod_cast hq₁
  have hq₂R : (((a₂.2 - a₁.2).val : ℝ) - ((a₂.2.val : ℝ) - (a₁.2.val : ℝ))) = 12 * (q₂ : ℝ) := by
    exact_mod_cast hq₂
  have hb₁R : (((a₂.1 - a₁.1).val : ℝ) - ((a₂.1.val : ℝ) - (a₁.1.val : ℝ))) * (b.1.val : ℝ) =
      12 * (q₁ : ℝ) * (b.1.val : ℝ) := congrArg (· * (b.1.val : ℝ)) hq₁R
  have hb₂R : (((a₂.2 - a₁.2).val : ℝ) - ((a₂.2.val : ℝ) - (a₁.2.val : ℝ))) * (b.2.val : ℝ) =
      12 * (q₂ : ℝ) * (b.2.val : ℝ) := congrArg (· * (b.2.val : ℝ)) hq₂R
  unfold dot12
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  linarith

lemma e_div12_of_zmod12 (x y : ℤ) (h : (x : ZMod 12) = (y : ZMod 12)) :
    e ((x : ℝ) / 12) = e ((y : ℝ) / 12) := by
  have hdvd : (12 : ℤ) ∣ x - y :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; rw [h, sub_self])
  rcases hdvd with ⟨q, hq⟩
  refine e_eq_of_sub_int _ _ q ?_
  have hqR : (x : ℝ) - (y : ℝ) = 12 * (q : ℝ) := by exact_mod_cast hq
  linarith

/-- Explicit bijection `ZMod 6 × ZMod 2 ≃ ZMod 12` matching table (22) for `(r, ε) ↦ y`. -/
def rsToY (p : ZMod 6 × ZMod 2) : ZMod 12 :=
  match p.1.val, p.2.val with
  | 0, 0 => 0
  | 0, _ => 10
  | 1, 0 => 9
  | 1, _ => 11
  | 2, 0 => 2
  | 2, _ => 6
  | 3, 0 => 5
  | 3, _ => 7
  | 4, 0 => 4
  | 4, _ => 8
  | 5, 0 => 3
  | _, _ => 1

def yToRS (y : ZMod 12) : ZMod 6 × ZMod 2 :=
  match y.val with
  | 0 => (0, 0)
  | 1 => (5, 1)
  | 2 => (2, 0)
  | 3 => (5, 0)
  | 4 => (4, 0)
  | 5 => (3, 0)
  | 6 => (2, 1)
  | 7 => (3, 1)
  | 8 => (4, 1)
  | 9 => (1, 0)
  | 10 => (0, 1)
  | _ => (1, 1)

def rsEquiv : ZMod 6 × ZMod 2 ≃ ZMod 12 where
  toFun := rsToY
  invFun := yToRS
  left_inv := by decide
  right_inv := by decide

def sRep (r : ZMod 6) : ZMod 12 :=
  match r.val with
  | 0 => 0
  | 1 => 2
  | 2 => 4
  | 3 => 0
  | 4 => 5
  | _ => 1

lemma v2_dot_E_mod12 (k : ZMod 6) (δ : ZMod 2) (r : ZMod 6) (ε : ZMod 2) :
    let a := v2Param (k, δ)
    let y := rsEquiv (r, ε)
    (((a.1.val : ℤ) * ((f y).val : ℤ) + (a.2.val : ℤ) * (y.val : ℤ)) : ZMod 12) =
      (((2 * (k.val : ℤ) * (r.val : ℤ) + (δ.val : ℤ) * ((sRep r).val : ℤ) +
          6 * (δ.val : ℤ) * (ε.val : ℤ)) : ℤ) : ZMod 12) := by
  revert k δ r ε
  decide

lemma two_mul_sub_zmod6_mod12 (k₁ k₂ : ZMod 6) :
    (2 * ((k₁ - k₂).val : ℤ) : ZMod 12) = (2 * ((k₁.val : ℤ) - (k₂.val : ℤ)) : ZMod 12) := by
  revert k₁ k₂
  decide

lemma six_mul_sub_zmod2_mod12 (δ₁ δ₂ : ZMod 2) :
    (6 * ((δ₁ - δ₂).val : ℤ) : ZMod 12) = (6 * ((δ₁.val : ℤ) - (δ₂.val : ℤ)) : ZMod 12) := by
  revert δ₁ δ₂
  decide

/-- First half of Lemma 4.2 for `V₂`: `V₂` is a spectrum of `E`. -/
lemma V₂_orth_on_E (p₁ p₂ : ZMod 6 × ZMod 2) (hne : p₁ ≠ p₂) :
    ∑ y : ZMod 12,
      e (dot12 (v2Param p₁) (f y, y)) * star (e (dot12 (v2Param p₂) (f y, y))) = 0 := by
  rcases p₁ with ⟨k₁, δ₁⟩
  rcases p₂ with ⟨k₂, δ₂⟩
  rw [← Equiv.sum_comp rsEquiv]
  rw [Fintype.sum_prod_type]
  have hterm : ∀ r : ZMod 6, ∀ ε : ZMod 2,
      e (dot12 (v2Param (k₁, δ₁)) (f (rsEquiv (r, ε)), rsEquiv (r, ε))) *
        star (e (dot12 (v2Param (k₂, δ₂)) (f (rsEquiv (r, ε)), rsEquiv (r, ε)))) =
      e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) *
        e ((((δ₁.val : ℝ) - (δ₂.val : ℝ)) * ((sRep r).val : ℝ)) / 12) *
        e (((δ₁ - δ₂).val : ℝ) * (ε.val : ℝ) / 2) := by
    intro r ε
    rw [star_e, ← e_add, ← e_add, ← e_add]
    set a₁ := v2Param (k₁, δ₁)
    set a₂ := v2Param (k₂, δ₂)
    set y := rsEquiv (r, ε)
    have hL :
        dot12 a₁ (f y, y) + -dot12 a₂ (f y, y) =
          ((((a₁.1.val : ℤ) * ((f y).val : ℤ) + (a₁.2.val : ℤ) * (y.val : ℤ)) -
            ((a₂.1.val : ℤ) * ((f y).val : ℤ) + (a₂.2.val : ℤ) * (y.val : ℤ)) : ℤ) : ℝ) / 12 := by
      unfold dot12
      push_cast
      ring
    have hR :
        (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6 +
          (((δ₁.val : ℝ) - (δ₂.val : ℝ)) * ((sRep r).val : ℝ)) / 12) +
          ((δ₁ - δ₂).val : ℝ) * (ε.val : ℝ) / 2 =
        (((2 * ((k₁ - k₂).val : ℤ) * (r.val : ℤ) +
          ((δ₁.val : ℤ) - (δ₂.val : ℤ)) * ((sRep r).val : ℤ) +
          6 * ((δ₁ - δ₂).val : ℤ) * (ε.val : ℤ)) : ℤ) : ℝ) / 12 := by
      push_cast
      ring
    rw [hL, hR]
    apply e_div12_of_zmod12
    have hm1 := v2_dot_E_mod12 k₁ δ₁ r ε
    have hm2 := v2_dot_E_mod12 k₂ δ₂ r ε
    have hk := two_mul_sub_zmod6_mod12 k₁ k₂
    have hδ := six_mul_sub_zmod2_mod12 δ₁ δ₂
    push_cast at hm1 hm2 hk hδ ⊢
    calc
      (((a₁.1.val : ZMod 12) * ((f y).val : ZMod 12) + (a₁.2.val : ZMod 12) * (y.val : ZMod 12)) -
        ((a₂.1.val : ZMod 12) * ((f y).val : ZMod 12) + (a₂.2.val : ZMod 12) * (y.val : ZMod 12)))
        = (2 * (k₁.val : ZMod 12) * (r.val : ZMod 12) + (δ₁.val : ZMod 12) * ((sRep r).val : ZMod 12) +
            6 * (δ₁.val : ZMod 12) * (ε.val : ZMod 12)) -
          (2 * (k₂.val : ZMod 12) * (r.val : ZMod 12) + (δ₂.val : ZMod 12) * ((sRep r).val : ZMod 12) +
            6 * (δ₂.val : ZMod 12) * (ε.val : ZMod 12)) := by
            rw [hm1, hm2]
      _ = (2 * ((k₁.val : ZMod 12) - (k₂.val : ZMod 12))) * (r.val : ZMod 12) +
          ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12)) * ((sRep r).val : ZMod 12) +
          (6 * ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12))) * (ε.val : ZMod 12) := by ring
      _ = (2 * ((k₁ - k₂).val : ZMod 12)) * (r.val : ZMod 12) +
          ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12)) * ((sRep r).val : ZMod 12) +
          (6 * ((δ₁ - δ₂).val : ZMod 12)) * (ε.val : ZMod 12) := by
            rw [← hk, ← hδ]
      _ = 2 * ((k₁ - k₂).val : ZMod 12) * (r.val : ZMod 12) +
          ((δ₁.val : ZMod 12) - (δ₂.val : ZMod 12)) * ((sRep r).val : ZMod 12) +
          6 * ((δ₁ - δ₂).val : ZMod 12) * (ε.val : ZMod 12) := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  by_cases hδ : δ₁ = δ₂
  · subst hδ
    have hk_ne : k₁ - k₂ ≠ 0 := by
      intro h0
      exact hne (Prod.ext (sub_eq_zero.mp h0) rfl)
    have hinner : ∀ r : ZMod 6,
        e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) *
          e ((((δ₁.val : ℝ) - (δ₁.val : ℝ)) * ((sRep r).val : ℝ)) / 12) *
          ∑ ε : ZMod 2, e (((δ₁ - δ₁).val : ℝ) * (ε.val : ℝ) / 2) =
        2 * e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) := by
      intro r
      simp [e_zero]
      ring
    simp_rw [hinner, ← Finset.mul_sum]
    have hsum6 : ∑ r : ZMod 6, e (((k₁ - k₂).val : ℝ) * (r.val : ℝ) / 6) = 0 := by
      simpa using sum_e_zmod_eq_zero (n := 6) (k₁ - k₂) hk_ne
    rw [hsum6, mul_zero]
  · have hδ_ne : δ₁ - δ₂ ≠ 0 := sub_ne_zero.mpr hδ
    have hsum2 : ∑ ε : ZMod 2, e (((δ₁ - δ₂).val : ℝ) * (ε.val : ℝ) / 2) = 0 := by
      simpa using sum_e_zmod_eq_zero (n := 2) (δ₁ - δ₂) hδ_ne
    simp_rw [hsum2, mul_zero, Finset.sum_const_zero]

/-- Spectral symmetry via `M * Mᴴ = 12 • 1 → Mᴴ * M = 12 • 1`: `E` is a spectrum of `V₂`. -/
lemma E_orth_on_V₂ (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V₂, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  let M : Matrix (ZMod 12) (ZMod 12) ℂ :=
    Matrix.of fun i j => e (dot12 (v2Param (rsEquiv.symm i)) (f j, j))
  have hMMH : ((12 : ℂ)⁻¹ • M) * Mᴴ = 1 := by
    ext i₁ i₂
    simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
      Matrix.one_apply]
    have hpull :
        ∑ j : ZMod 12, ((12 : ℂ)⁻¹ * M i₁ j) * star (M i₂ j) =
          (12 : ℂ)⁻¹ * ∑ j : ZMod 12, M i₁ j * star (M i₂ j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hpull]
    dsimp only [M, Matrix.of_apply]
    by_cases hi : i₁ = i₂
    · subst hi
      have hdiag : ∀ j : ZMod 12,
          e (dot12 (v2Param (rsEquiv.symm i₁)) (f j, j)) *
            star (e (dot12 (v2Param (rsEquiv.symm i₁)) (f j, j))) = 1 := by
        intro j
        rw [star_e, ← e_add, add_neg_cancel, e_zero]
      simp_rw [hdiag]
      simp
    · have hp_ne : rsEquiv.symm i₁ ≠ rsEquiv.symm i₂ := fun h => hi (rsEquiv.symm.injective h)
      rw [V₂_orth_on_E _ _ hp_ne, mul_zero, if_neg hi]
  have hMHM : Mᴴ * ((12 : ℂ)⁻¹ • M) = 1 := mul_eq_one_comm.mp hMMH
  have hentry := congrFun (congrFun hMHM y₁) y₂
  simp only [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Matrix.conjTranspose_apply,
    Matrix.one_apply, if_neg hne] at hentry
  dsimp only [M, Matrix.of_apply] at hentry
  have hsum0 :
      ∑ i : ZMod 12,
        star (e (dot12 (v2Param (rsEquiv.symm i)) (f y₁, y₁))) *
          e (dot12 (v2Param (rsEquiv.symm i)) (f y₂, y₂)) = 0 := by
    have hfactor :
        ∑ x : ZMod 12,
          star (e (dot12 (v2Param (rsEquiv.symm x)) (f y₁, y₁))) *
            ((12 : ℂ)⁻¹ * e (dot12 (v2Param (rsEquiv.symm x)) (f y₂, y₂))) =
        (12 : ℂ)⁻¹ *
          ∑ x : ZMod 12,
            star (e (dot12 (v2Param (rsEquiv.symm x)) (f y₁, y₁))) *
              e (dot12 (v2Param (rsEquiv.symm x)) (f y₂, y₂)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun _ _ => by ring
    rw [hfactor] at hentry
    exact (mul_eq_zero.mp hentry).resolve_left (by norm_num)
  rw [V₂_eq_image_v2Param, Finset.sum_image (fun _ _ _ _ h => v2Param_injective h)]
  rw [← Equiv.sum_comp rsEquiv.symm]
  convert hsum0 using 2 with i
  have hcomm : ∀ a b : H12, dot12 a b = dot12 b a := by
    intro a b
    unfold dot12
    ring
  rw [e_dot12_congr, hcomm (f y₂, y₂), hcomm (f y₁, y₁), mul_comm]

lemma E_orth_on_V₀ (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V₀, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  unfold V₀
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.snd h)]
  have hterm : ∀ k : ZMod 12,
      e (dot12 ((f y₂, y₂) - (f y₁, y₁)) (0, k)) =
        e ((((y₂ - y₁).val : ℝ) * (k.val : ℝ)) / 12) := by
    intro k
    unfold dot12
    simp
  simp_rw [hterm]
  simpa using sum_e_zmod_eq_zero (n := 12) (y₂ - y₁) (sub_ne_zero.mpr hne.symm)

lemma f_add_id_injective : Function.Injective (fun y : ZMod 12 => f y + y) := by
  decide

lemma E_orth_on_V₁ (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V₁, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  unfold V₁
  rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
  set d : ZMod 12 := (f y₂ + y₂) - (f y₁ + y₁)
  have hd_ne : d ≠ 0 := by
    intro h0
    exact hne (f_add_id_injective (sub_eq_zero.mp h0).symm)
  have hterm : ∀ k : ZMod 12,
      e (dot12 ((f y₂, y₂) - (f y₁, y₁)) (k, k)) = e (((d.val : ℝ) * (k.val : ℝ)) / 12) := by
    intro k
    have hL :
        dot12 ((f y₂, y₂) - (f y₁, y₁)) (k, k) =
          (((((f y₂ - f y₁).val : ℤ) + ((y₂ - y₁).val : ℤ)) * (k.val : ℤ) : ℤ) : ℝ) / 12 := by
      unfold dot12
      simp only [Prod.fst_sub, Prod.snd_sub]
      push_cast
      ring
    have hR : ((d.val : ℝ) * (k.val : ℝ)) / 12 = ((((d.val : ℤ) * (k.val : ℤ)) : ℤ) : ℝ) / 12 := by
      push_cast
      ring
    rw [hL, hR]
    apply e_div12_of_zmod12
    push_cast
    simp only [ZMod.natCast_zmod_val, d]
    ring
  simp_rw [hterm]
  simpa using sum_e_zmod_eq_zero (n := 12) d hd_ne

lemma E_orth_on_layer (t : ZMod 5) (y₁ y₂ : ZMod 12) (hne : y₁ ≠ y₂) :
    ∑ a ∈ V_layer t, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) a) = 0 := by
  fin_cases t
  · exact E_orth_on_V₀ y₁ y₂ hne
  · exact E_orth_on_V₀ y₁ y₂ hne
  · exact E_orth_on_V₀ y₁ y₂ hne
  · exact E_orth_on_V₂ y₁ y₂ hne
  · exact E_orth_on_V₁ y₁ y₂ hne

/- ### Theorem 1: Orthogonality of `Λ_plus` on `A_plus` -/

lemma crt_char_eq (e₁ e₂ h : H12) (r₁ r₂ t : ZMod 5) :
    let u := Ψ (e₁, r₁)
    let v := Ψ (e₂, r₂)
    let a := Φ (h, t)
    Complex.exp (2 * Real.pi * Complex.I *
      ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
       (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ))) =
    e (dot12 (e₂ - e₁) h) * e (((r₂ - r₁).val : ℝ) * (t.val : ℝ) / 5) := by
  intro u v a
  have hcast :
      Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ))) =
      e ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ)) := by
    unfold e
    push_cast
    rfl
  rw [hcast, ← e_add]
  have hmod60 :
      ((((v.1.val : ℤ) - (u.1.val : ℤ)) * (a.1.val : ℤ) -
        5 * (((e₂.1 - e₁.1).val : ℤ) * (h.1.val : ℤ)) -
        12 * (((r₂ - r₁).val : ℤ) * (t.val : ℤ)) : ℤ) : ZMod 60) = 0 := by
    have hv1 : (v.1.val : ZMod 60) = 5 * (e₂.1.val : ZMod 60) + 12 * (r₂.val : ZMod 60) := by
      simp [v, Ψ]
    have hu1 : (u.1.val : ZMod 60) = 5 * (e₁.1.val : ZMod 60) + 12 * (r₁.val : ZMod 60) := by
      simp [u, Ψ]
    have ha1 : (a.1.val : ZMod 60) = 25 * (h.1.val : ZMod 60) + 36 * (t.val : ZMod 60) := by
      simp [a, Φ]
    have he12 : (5 : ZMod 60) * ((e₂.1 - e₁.1).val : ZMod 60) =
        5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) := by
      have hdiff : ((e₂.1 - e₁.1).val : ℤ) - ((e₂.1.val : ℤ) - (e₁.1.val : ℤ)) ≡ 0 [ZMOD 12] := by
        rw [Int.modEq_zero_iff_dvd]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp (by push_cast; simp)
      rcases Int.modEq_zero_iff_dvd.mp hdiff with ⟨q, hq⟩
      have hq60 := congrArg (Int.cast (R := ZMod 60)) hq
      have h512 : (5 : ZMod 60) * 12 = 0 := by decide
      push_cast at hq60
      calc
        (5 : ZMod 60) * ((e₂.1 - e₁.1).val : ZMod 60)
          = 5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) +
              5 * (((e₂.1 - e₁.1).val : ZMod 60) - ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60))) := by
              ring
        _ = 5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) + (5 * 12) * (q : ZMod 60) := by
              rw [hq60]; ring
        _ = 5 * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) := by rw [h512, zero_mul, add_zero]
    have hr5 : (12 : ZMod 60) * ((r₂ - r₁).val : ZMod 60) =
        12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) := by
      have hdiff : ((r₂ - r₁).val : ℤ) - ((r₂.val : ℤ) - (r₁.val : ℤ)) ≡ 0 [ZMOD 5] := by
        rw [Int.modEq_zero_iff_dvd]
        exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 5).mp (by push_cast; simp)
      rcases Int.modEq_zero_iff_dvd.mp hdiff with ⟨q, hq⟩
      have hq60 := congrArg (Int.cast (R := ZMod 60)) hq
      have h125 : (12 : ZMod 60) * 5 = 0 := by decide
      push_cast at hq60
      calc
        (12 : ZMod 60) * ((r₂ - r₁).val : ZMod 60)
          = 12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) +
              12 * (((r₂ - r₁).val : ZMod 60) - ((r₂.val : ZMod 60) - (r₁.val : ZMod 60))) := by
              ring
        _ = 12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) + (12 * 5) * (q : ZMod 60) := by
              rw [hq60]; ring
        _ = 12 * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) := by rw [h125, zero_mul, add_zero]
    push_cast
    rw [hv1, hu1, ha1]
    have h125 : (5 : ZMod 60) * 25 = 5 := by decide
    have h180 : (5 : ZMod 60) * 36 = 0 := by decide
    have h300 : (12 : ZMod 60) * 25 = 0 := by decide
    have h432 : (12 : ZMod 60) * 36 = 12 := by decide
    calc
      ((5 * (e₂.1.val : ZMod 60) + 12 * (r₂.val : ZMod 60)) -
        (5 * (e₁.1.val : ZMod 60) + 12 * (r₁.val : ZMod 60))) *
        (25 * (h.1.val : ZMod 60) + 36 * (t.val : ZMod 60)) -
        5 * (((e₂.1 - e₁.1).val : ZMod 60) * (h.1.val : ZMod 60)) -
        12 * (((r₂ - r₁).val : ZMod 60) * (t.val : ZMod 60))
        = (5 * 25) * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) * (h.1.val : ZMod 60) +
          (5 * 36) * ((e₂.1.val : ZMod 60) - (e₁.1.val : ZMod 60)) * (t.val : ZMod 60) +
          (12 * 25) * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) * (h.1.val : ZMod 60) +
          (12 * 36) * ((r₂.val : ZMod 60) - (r₁.val : ZMod 60)) * (t.val : ZMod 60) -
          (5 * ((e₂.1 - e₁.1).val : ZMod 60)) * (h.1.val : ZMod 60) -
          (12 * ((r₂ - r₁).val : ZMod 60)) * (t.val : ZMod 60) := by ring
      _ = 0 := by rw [h125, h180, h300, h432, he12, hr5]; ring
  have hmod12 :
      ((((v.2.val : ℤ) - (u.2.val : ℤ)) * (a.2.val : ℤ) -
        ((e₂.2 - e₁.2).val : ℤ) * (h.2.val : ℤ) : ℤ) : ZMod 12) = 0 := by
    have hv2 : v.2 = e₂.2 := rfl
    have hu2 : u.2 = e₁.2 := rfl
    have ha2 : a.2 = h.2 := rfl
    rw [hv2, hu2, ha2]
    push_cast
    simp only [ZMod.natCast_zmod_val]
    ring
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 60).mp hmod60 with ⟨q₁, hq₁⟩
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd _ 12).mp hmod12 with ⟨q₂, hq₂⟩
  refine e_eq_of_sub_int _ _ (q₁ + q₂) ?_
  have hq₁R :
      (((v.1.val : ℝ) - (u.1.val : ℝ)) * (a.1.val : ℝ) -
        5 * (((e₂.1 - e₁.1).val : ℝ) * (h.1.val : ℝ)) -
        12 * (((r₂ - r₁).val : ℝ) * (t.val : ℝ))) = 60 * (q₁ : ℝ) := by
    exact_mod_cast hq₁
  have hq₂R :
      (((v.2.val : ℝ) - (u.2.val : ℝ)) * (a.2.val : ℝ) -
        ((e₂.2 - e₁.2).val : ℝ) * (h.2.val : ℝ)) = 12 * (q₂ : ℝ) := by
    exact_mod_cast hq₂
  unfold dot12
  simp only [Prod.fst_sub, Prod.snd_sub]
  push_cast
  linarith

lemma Λ_plus_orth :
    ∀ u ∈ Λ_plus, ∀ v ∈ Λ_plus, u ≠ v →
      ∑ a ∈ A_plus,
        Complex.exp (2 * Real.pi * Complex.I *
          ((((v.1.val : ℝ) - (u.1.val : ℝ)) / 60) * (a.1.val : ℝ) +
           (((v.2.val : ℝ) - (u.2.val : ℝ)) / 12) * (a.2.val : ℝ))) = 0 := by
  intro u hu v hv huv
  unfold Λ_plus at hu hv
  simp only [Finset.mem_image, Finset.mem_product, Finset.mem_univ, and_true] at hu hv
  rcases hu with ⟨⟨e₁, r₁⟩, he₁, rfl⟩
  rcases hv with ⟨⟨e₂, r₂⟩, he₂, rfl⟩
  unfold E at he₁ he₂
  simp only [Finset.mem_image, Finset.mem_univ, true_and] at he₁ he₂
  rcases he₁ with ⟨y₁, rfl⟩
  rcases he₂ with ⟨y₂, rfl⟩
  have hne : ((f y₁, y₁), r₁) ≠ ((f y₂, y₂), r₂) := fun h => huv (congrArg Ψ h)
  unfold A_plus
  rw [Finset.sum_image (fun _ _ _ _ h => Φ.injective h)]
  rw [A_tilde_eq_biUnion, Finset.sum_biUnion]
  · have hstep :
        ∑ t : ZMod 5,
          ∑ x ∈ (V_layer t).image (fun h => (h, t)),
            Complex.exp (2 * Real.pi * Complex.I *
              ((((Ψ ((f y₂, y₂), r₂)).1.val : ℝ) - ((Ψ ((f y₁, y₁), r₁)).1.val : ℝ)) / 60 *
                ((Φ x).1.val : ℝ) +
               (((Ψ ((f y₂, y₂), r₂)).2.val : ℝ) - ((Ψ ((f y₁, y₁), r₁)).2.val : ℝ)) / 12 *
                ((Φ x).2.val : ℝ))) =
        ∑ t : ZMod 5,
          (∑ h ∈ V_layer t, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) h)) *
            e (((r₂ - r₁).val : ℝ) * (t.val : ℝ) / 5) := by
      refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_image (fun _ _ _ _ h => congrArg Prod.fst h)]
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun h _ => ?_
      exact crt_char_eq (f y₁, y₁) (f y₂, y₂) h r₁ r₂ t
    rw [hstep]
    by_cases hy : y₁ = y₂
    · subst hy
      have hr : r₂ - r₁ ≠ 0 := by
        intro h0
        have : r₁ = r₂ := (sub_eq_zero.mp h0).symm
        exact hne (by simp [this])
      have hlayer : ∀ t : ZMod 5,
          ∑ h ∈ V_layer t, e (dot12 ((f y₁, y₁) - (f y₁, y₁)) h) = 12 := by
        intro t
        have hdot : ∀ h : H12, e (dot12 ((f y₁, y₁) - (f y₁, y₁)) h) = 1 := by
          intro h
          simp [dot12, e_zero]
        simp_rw [hdot]
        rw [Finset.sum_const, nsmul_eq_mul, mul_one, V_layer_card t]
        norm_num
      simp_rw [hlayer, ← Finset.mul_sum]
      have hsum5 : ∑ t : ZMod 5, e (((r₂ - r₁).val : ℝ) * (t.val : ℝ) / 5) = 0 := by
        simpa using sum_e_zmod_eq_zero (n := 5) (r₂ - r₁) hr
      rw [hsum5, mul_zero]
    · have hzero : ∀ t : ZMod 5,
          ∑ h ∈ V_layer t, e (dot12 ((f y₂, y₂) - (f y₁, y₁)) h) = 0 := fun t =>
        E_orth_on_layer t y₁ y₂ hy
      simp_rw [hzero, zero_mul, Finset.sum_const_zero]
  · intro t₁ _ t₂ _ ht
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro p hp₁ hp₂
    simp only [Finset.mem_image] at hp₁ hp₂
    rcases hp₁ with ⟨h₁, _, rfl⟩
    rcases hp₂ with ⟨h₂, _, heq⟩
    exact ht (congrArg Prod.snd heq).symm

/- ### Tiling infrastructure and Proposition 4.3 (`no_common_complement`) -/

/-- Translational tiling `A + B = G` (every `g ∈ G` has a unique representation `a + b`). -/
def Tiles {G : Type*} [AddCommGroup G] (A B : Finset G) : Prop :=
  ∀ g : G, ∃! p : {a // a ∈ A} × {b // b ∈ B}, p.1.1 + p.2.1 = g

lemma Tiles.unique_rep {G : Type*} [AddCommGroup G] {A B : Finset G} (hT : Tiles A B)
    {a₁ a₂ b₁ b₂ : G} (ha₁ : a₁ ∈ A) (ha₂ : a₂ ∈ A) (hb₁ : b₁ ∈ B) (hb₂ : b₂ ∈ B)
    (heq : a₁ + b₁ = a₂ + b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  rcases hT (a₁ + b₁) with ⟨p, _, huniq⟩
  let p₁ : {a // a ∈ A} × {b // b ∈ B} := (⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩)
  let p₂ : {a // a ∈ A} × {b // b ∈ B} := (⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩)
  have h1 : p₁ = p := huniq p₁ rfl
  have h2 : p₂ = p := huniq p₂ heq.symm
  have h12 : p₁ = p₂ := h1.trans h2.symm
  exact ⟨congrArg (fun x => x.1.1) h12, congrArg (fun x => x.2.1) h12⟩

lemma Tiles.card_mul {G : Type*} [AddCommGroup G] [Fintype G]
    {A B : Finset G} (hT : Tiles A B) : A.card * B.card = Fintype.card G := by
  have hbij : Function.Bijective (fun p : {a // a ∈ A} × {b // b ∈ B} => p.1.1 + p.2.1) := by
    constructor
    · intro p₁ p₂ h
      rcases p₁ with ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩
      rcases p₂ with ⟨⟨a₂, ha₂⟩, ⟨b₂, hb₂⟩⟩
      rcases hT.unique_rep ha₁ ha₂ hb₁ hb₂ h with ⟨rfl, rfl⟩
      rfl
    · intro g
      rcases hT g with ⟨p, hp, _⟩
      exact ⟨p, hp⟩
  have hcard := Fintype.card_of_bijective hbij
  simpa [Fintype.card_prod, Fintype.card_coe] using hcard

lemma Tiles.of_addEquiv {G₁ G₂ : Type*} [AddCommGroup G₁] [AddCommGroup G₂]
    [DecidableEq G₁] [DecidableEq G₂] (e : G₁ ≃+ G₂) {A : Finset G₁} {B : Finset G₂}
    (hT : Tiles (A.image e) B) : Tiles A (B.image e.symm) := by
  intro g
  rcases hT (e g) with ⟨⟨⟨a', ha'⟩, ⟨b', hb'⟩⟩, hab, huniq⟩
  simp only [Finset.mem_image] at ha'
  rcases ha' with ⟨a, ha, rfl⟩
  refine ⟨(⟨a, ha⟩, ⟨e.symm b', Finset.mem_image.mpr ⟨b', hb', rfl⟩⟩), ?_, ?_⟩
  · apply e.injective
    simpa [map_add] using hab
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ hsum
    simp only [Finset.mem_image] at hb₁
    rcases hb₁ with ⟨b₁', hb₁', rfl⟩
    have hsum' : e a₁ + b₁' = e g := by
      have := congrArg e hsum
      simpa [map_add] using this
    have heq := huniq (⟨e a₁, Finset.mem_image.mpr ⟨a₁, ha₁, rfl⟩⟩, ⟨b₁', hb₁'⟩) hsum'
    have ha_eq : a₁ = a := e.injective (congrArg (fun x => x.1.1) heq)
    have hb_eq : b₁' = b' := congrArg (fun x => x.2.1) heq
    subst ha_eq
    subst hb_eq
    rfl

lemma Tiles.translate_right {G : Type*} [AddCommGroup G] [DecidableEq G]
    {A B : Finset G} (hT : Tiles A B) (g₀ : G) : Tiles A (B.image (fun b => b - g₀)) := by
  intro g
  rcases hT (g + g₀) with ⟨⟨⟨a, ha⟩, ⟨b, hb⟩⟩, hab, huniq⟩
  refine ⟨(⟨a, ha⟩, ⟨b - g₀, Finset.mem_image.mpr ⟨b, hb, rfl⟩⟩), ?_, ?_⟩
  · dsimp only
    calc
      a + (b - g₀) = (a + b) - g₀ := by abel
      _ = (g + g₀) - g₀ := by rw [hab]
      _ = g := by abel
  · rintro ⟨⟨a₁, ha₁⟩, ⟨b₁, hb₁⟩⟩ hsum
    simp only [Finset.mem_image] at hb₁
    rcases hb₁ with ⟨b₁', hb₁', rfl⟩
    have hsum' : a₁ + b₁' = g + g₀ := by
      dsimp only at hsum
      calc
        a₁ + b₁' = a₁ + (b₁' - g₀) + g₀ := by abel
        _ = g + g₀ := by rw [hsum]
    have heq := huniq (⟨a₁, ha₁⟩, ⟨b₁', hb₁'⟩) hsum'
    have ha_eq : a₁ = a := congrArg (fun x => x.1.1) heq
    have hb_eq : b₁' = b := congrArg (fun x => x.2.1) heq
    subst ha_eq
    subst hb_eq
    rfl

/-- Quotient homomorphism `φ : ZMod 12 × ZMod 12 →+ ZMod 4 × ZMod 6`, `(x, y) ↦ (x mod 4, x + y mod 6)`. -/
def φ : H12 →+ ZMod 4 × ZMod 6 where
  toFun p :=
    (ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) p.1,
     ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) (p.1 + p.2))
  map_zero' := by simp
  map_add' p q := by
    ext
    · simp
    · simp only [Prod.fst_add, Prod.snd_add, map_add]
      ring

lemma φ_surjective : Function.Surjective φ := by
  rintro ⟨r, s⟩
  refine ⟨((r.val : ZMod 12), ((s.val : ZMod 12) - (r.val : ZMod 12))), ?_⟩
  apply Prod.ext
  · change ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) (r.val : ZMod 12) = r
    rw [map_natCast, ZMod.natCast_zmod_val]
  · change ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) ((r.val : ZMod 12) + ((s.val : ZMod 12) - (r.val : ZMod 12))) = s
    rw [add_sub_cancel, map_natCast, ZMod.natCast_zmod_val]

lemma ker_φ_subset_V₂ (p : H12) (hp : φ p = 0) : p ∈ V₂ := by
  rcases p with ⟨x, y⟩
  revert x y hp
  decide

lemma V₂_image_φ :
    V₂.image φ = ({((0 : ZMod 4), (0 : ZMod 6)), ((1 : ZMod 4), (3 : ZMod 6))} : Finset (ZMod 4 × ZMod 6)) := by
  decide

lemma cast12_to_4_fiber_card (r : ZMod 4) :
    (Finset.univ.filter (fun x : ZMod 12 => ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) x = r)).card = 3 := by
  revert r
  decide

lemma parity_add_sub_12 (x y : ZMod 12) :
    (ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) (x + y)).val % 2 = 0 ↔ (x - y).val % 2 = 0 := by
  revert x y
  decide

lemma zmod6_add3_odd (t : ZMod 6) (ht : t.val % 2 = 0) : (t + 3).val % 2 ≠ 0 := by
  revert t ht; decide

lemma zmod6_add3_even (s : ZMod 6) (hs : s.val % 2 ≠ 0) : (s + 3).val % 2 = 0 := by
  revert s hs; decide

lemma zmod6_add3_add3 (s : ZMod 6) : s + 3 + 3 = s := by
  revert s; decide

/-- Proposition 4.3: `V₀, V₁, V₂` have no common tiling complement in `ZMod 12 × ZMod 12`. -/
lemma no_common_complement :
    ¬ ∃ C : Finset H12, Tiles V₀ C ∧ Tiles V₁ C ∧ Tiles V₂ C := by
  rintro ⟨C, hT0, hT1, hT2⟩
  -- Step 1: `C` is a graph `{(x, g x) : x ∈ ZMod 12}`.
  have hC_card : C.card = 12 := by
    have hmul := hT0.card_mul
    rw [V₀_card] at hmul
    have hcardH : Fintype.card H12 = 144 := by simp [H12]
    omega
  have hfst_inj : ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁.1 = c₂.1 → c₁ = c₂ := by
    intro c₁ hc₁ c₂ hc₂ h1
    have hv₁ : ((0 : ZMod 12), c₂.2) ∈ V₀ := Finset.mem_image.mpr ⟨c₂.2, Finset.mem_univ _, rfl⟩
    have hv₂ : ((0 : ZMod 12), c₁.2) ∈ V₀ := Finset.mem_image.mpr ⟨c₁.2, Finset.mem_univ _, rfl⟩
    have hsum : ((0 : ZMod 12), c₂.2) + c₁ = ((0 : ZMod 12), c₁.2) + c₂ := by
      ext
      · simp [h1]
      · simp [add_comm]
    exact (hT0.unique_rep hv₁ hv₂ hc₁ hc₂ hsum).2
  have hfst_surj : ∀ x : ZMod 12, ∃ y : ZMod 12, (x, y) ∈ C := by
    intro x
    rcases hT0 (x, 0) with ⟨⟨⟨a, ha⟩, ⟨c, hc⟩⟩, hac, _⟩
    unfold V₀ at ha
    simp only [Finset.mem_image, Finset.mem_univ, true_and] at ha
    rcases ha with ⟨k, rfl⟩
    have hx : c.1 = x := by
      have := congrArg Prod.fst hac
      simpa using this
    exact ⟨c.2, by rwa [← hx]⟩
  choose g hg using hfst_surj
  have hC_eq : C = Finset.univ.image (fun x : ZMod 12 => (x, g x)) := by
    ext ⟨x, y⟩
    constructor
    · intro hxy
      have heq := hfst_inj (x, y) hxy (x, g x) (hg x) rfl
      have hy : y = g x := congrArg Prod.snd heq
      subst hy
      exact Finset.mem_image.mpr ⟨x, Finset.mem_univ _, rfl⟩
    · intro hmem
      simp only [Finset.mem_image, Finset.mem_univ, true_and] at hmem
      rcases hmem with ⟨x', hx'⟩
      have hx : x' = x := congrArg Prod.fst hx'
      have hy : g x' = y := congrArg Prod.snd hx'
      subst hx; subst hy
      exact hg x'
  -- Step 2: `h(x) = x - g(x)` is a permutation of `ZMod 12`.
  let h : ZMod 12 → ZMod 12 := fun x => x - g x
  have hh_bij : Function.Bijective h := by
    rw [Finite.injective_iff_bijective.symm]
    intro x₁ x₂ h12
    have hgk : x₂ - x₁ = g x₂ - g x₁ := by
      dsimp only [h] at h12
      linear_combination -h12
    set k := x₂ - x₁
    have hv₁ : (k, k) ∈ V₁ := Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
    have hv₂ : ((0 : ZMod 12), (0 : ZMod 12)) ∈ V₁ := Finset.mem_image.mpr ⟨0, Finset.mem_univ _, rfl⟩
    have hsum : (k, k) + (x₁, g x₁) = (0, 0) + (x₂, g x₂) := by
      ext
      · simp [k]
      · simp [k, hgk]
    have heq := (hT1.unique_rep hv₁ hv₂ (hg x₁) (hg x₂) hsum).2
    exact congrArg Prod.fst heq
  -- Step 3: `φ` is injective on `C`, and `Q + P = ZMod 4 × ZMod 6` is a direct tiling.
  have hφ_inj_C : Set.InjOn φ (C : Set H12) := by
    intro c₁ hc₁ c₂ hc₂ hφ
    have hker : φ (c₁ - c₂) = 0 := by rw [map_sub, hφ, sub_self]
    have hmemV₂ : c₁ - c₂ ∈ V₂ := ker_φ_subset_V₂ (c₁ - c₂) hker
    have h0V₂ : (0 : H12) ∈ V₂ := by decide
    have hsum : (c₁ - c₂) + c₂ = 0 + c₁ := by abel
    exact (hT2.unique_rep hmemV₂ h0V₂ hc₂ hc₁ hsum).2.symm
  let P : Finset (ZMod 4 × ZMod 6) := C.image φ
  let Q : Finset (ZMod 4 × ZMod 6) := {((0 : ZMod 4), (0 : ZMod 6)), ((1 : ZMod 4), (3 : ZMod 6))}
  have hP_card : P.card = 12 := by
    rw [Finset.card_image_of_injOn hφ_inj_C, hC_card]
  have hQ_card : Q.card = 2 := by decide
  have hQP_tiles : Tiles Q P := by
    let addMap : {q // q ∈ Q} × {p // p ∈ P} → ZMod 4 × ZMod 6 := fun x => x.1.1 + x.2.1
    have hsurj : Function.Surjective addMap := by
      intro z
      rcases φ_surjective z with ⟨w, rfl⟩
      rcases hT2 w with ⟨⟨⟨v, hv⟩, ⟨c, hc⟩⟩, hvc, _⟩
      have hφv : φ v ∈ Q := by
        dsimp only [Q]
        rw [← V₂_image_φ]
        exact Finset.mem_image.mpr ⟨v, hv, rfl⟩
      have hφc : φ c ∈ P := Finset.mem_image.mpr ⟨c, hc, rfl⟩
      refine ⟨(⟨φ v, hφv⟩, ⟨φ c, hφc⟩), ?_⟩
      dsimp only [addMap]
      rw [← map_add, hvc]
    have hcard_eq : Fintype.card ({q // q ∈ Q} × {p // p ∈ P}) = Fintype.card (ZMod 4 × ZMod 6) := by
      rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_coe, hQ_card, hP_card]
      simp
    have hbij : Function.Bijective addMap :=
      (Fintype.bijective_iff_surjective_and_card addMap).mpr ⟨hsurj, hcard_eq⟩
    intro z
    rcases hbij.2 z with ⟨x, hx⟩
    exact ⟨x, hx, fun y hy => hbij.1 (hy.trans hx.symm)⟩
  -- Step 4: Parity count on fibers `S r = {s : ZMod 6 | (r, s) ∈ P}`.
  let S : ZMod 4 → Finset (ZMod 6) := fun r => Finset.univ.filter (fun s => (r, s) ∈ P)
  have hmem_iff : ∀ r : ZMod 4, ∀ s : ZMod 6, (r, s) ∈ P ↔ (r - 1, s + 3) ∉ P := by
    intro r s
    have h0Q : ((0 : ZMod 4), (0 : ZMod 6)) ∈ Q := by simp [Q]
    have h1Q : ((1 : ZMod 4), (3 : ZMod 6)) ∈ Q := by simp [Q]
    constructor
    · intro h1 h2
      have hsum : ((0 : ZMod 4), (0 : ZMod 6)) + (r, s) =
          ((1 : ZMod 4), (3 : ZMod 6)) + (r - 1, s + 3) := by
        ext
        · simp
        · simp only [Prod.snd_add, zero_add]
          have : (3 : ZMod 6) + (s + 3) = s := by
            have h6 : (3 : ZMod 6) + 3 = 0 := by decide
            calc (3 : ZMod 6) + (s + 3) = s + (3 + 3) := by ring
            _ = s := by rw [h6, add_zero]
          exact this.symm
      have h01 := (hQP_tiles.unique_rep h0Q h1Q h1 h2 hsum).1
      have : (0 : ZMod 4) = 1 := congrArg Prod.fst h01
      exact (by decide : (0 : ZMod 4) ≠ 1) this
    · intro hnot
      rcases hQP_tiles (r, s) with ⟨⟨⟨q, hq⟩, ⟨p, hp⟩⟩, hqp, _⟩
      simp only [Q, Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl
      · have hp_eq : p = (r, s) := by
          ext
          · have := congrArg Prod.fst hqp; simpa using this
          · have := congrArg Prod.snd hqp; simpa using this
        rwa [← hp_eq]
      · have hp_eq : p = (r - 1, s + 3) := by
          ext
          · have := congrArg Prod.fst hqp
            dsimp only [Prod.fst_add] at this
            linear_combination this
          · have := congrArg Prod.snd hqp
            dsimp only [Prod.snd_add] at this
            have h6 : (3 : ZMod 6) + 3 = 0 := by decide
            calc
              p.2 = (3 + p.2) + 3 - (3 + 3) := by ring
              _ = s + 3 := by rw [this, h6, sub_zero]
        exact False.elim (hnot (hp_eq ▸ hp))
  have hS_card : ∀ r : ZMod 4, (S r).card = 3 := by
    intro r
    have hbij :
        S r =
          (Finset.univ.filter (fun x : ZMod 12 => ZMod.castHom (by decide : 4 ∣ 12) (ZMod 4) x = r)).image
            (fun x : ZMod 12 => ZMod.castHom (by decide : 6 ∣ 12) (ZMod 6) (x + g x)) := by
      ext s
      simp only [S, P, hC_eq, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      constructor
      · rintro ⟨⟨x', y'⟩, ⟨x, hxy⟩, hφ⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        refine ⟨x, ?_, ?_⟩
        · exact congrArg Prod.fst hφ
        · exact congrArg Prod.snd hφ
      · rintro ⟨x, hx, hs⟩
        refine ⟨(x, g x), ⟨x, rfl⟩, ?_⟩
        exact Prod.ext hx hs
    rw [hbij, Finset.card_image_of_injOn]
    · exact cast12_to_4_fiber_card r
    · intro x₁ hx₁ x₂ hx₂ hs
      simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ, true_and] at hx₁ hx₂
      have hφ_eq : φ (x₁, g x₁) = φ (x₂, g x₂) := Prod.ext (hx₁.trans hx₂.symm) hs
      have heq := hφ_inj_C (hg x₁) (hg x₂) hφ_eq
      exact congrArg Prod.fst heq
  let ev (r : ZMod 4) : ℕ := ((S r).filter (fun s : ZMod 6 => s.val % 2 = 0)).card
  let od (r : ZMod 4) : ℕ := ((S r).filter (fun s : ZMod 6 => s.val % 2 ≠ 0)).card
  have hev_add_od : ∀ r : ZMod 4, ev r + od r = 3 := by
    intro r
    dsimp only [ev, od]
    have hdisj :
        Disjoint ((S r).filter (fun s : ZMod 6 => s.val % 2 = 0))
          ((S r).filter (fun s : ZMod 6 => s.val % 2 ≠ 0)) := by
      rw [Finset.disjoint_left]
      intro s hs₁ hs₂
      simp only [Finset.mem_filter] at hs₁ hs₂
      exact hs₂.2 hs₁.2
    have hunion :
        (S r).filter (fun s : ZMod 6 => s.val % 2 = 0) ∪
          (S r).filter (fun s : ZMod 6 => s.val % 2 ≠ 0) = S r := by
      ext s
      simp only [Finset.mem_union, Finset.mem_filter]
      by_cases h0 : s.val % 2 = 0 <;> simp [h0]
    rw [← Finset.card_union_of_disjoint hdisj, hunion, hS_card r]
  have hev_step : ∀ r : ZMod 4, ev r + od (r - 1) = 3 := by
    intro r
    let evSet := (S r).filter (fun s : ZMod 6 => s.val % 2 = 0)
    let odSet := (S (r - 1)).filter (fun s : ZMod 6 => s.val % 2 ≠ 0)
    let allOdd : Finset (ZMod 6) := Finset.univ.filter (fun s : ZMod 6 => s.val % 2 ≠ 0)
    have hshift : evSet.image (fun s : ZMod 6 => s + 3) = allOdd \ odSet := by
      ext s
      simp only [evSet, odSet, allOdd, S, Finset.mem_image, Finset.mem_filter, Finset.mem_sdiff,
        Finset.mem_univ, true_and]
      constructor
      · rintro ⟨t, ⟨htP, htev⟩, rfl⟩
        have hodd : (t + 3).val % 2 ≠ 0 := zmod6_add3_odd t htev
        have hnotP : (r - 1, t + 3) ∉ P := (hmem_iff r t).mp htP
        exact ⟨hodd, fun h => hnotP h.1⟩
      · rintro ⟨hodd, hnot⟩
        refine ⟨s + 3, ?_, zmod6_add3_add3 s⟩
        have hev' : (s + 3).val % 2 = 0 := zmod6_add3_even s hodd
        have hnotP : (r - 1, (s + 3) + 3) ∉ P := by
          rw [zmod6_add3_add3]
          exact fun hP => hnot ⟨hP, hodd⟩
        exact ⟨(hmem_iff r (s + 3)).mpr hnotP, hev'⟩
    have hsub : odSet ⊆ allOdd := by
      intro s hs
      simp only [odSet, allOdd, Finset.mem_filter, Finset.mem_univ, true_and] at hs ⊢
      exact hs.2
    have hcard_shift : ev r = (allOdd \ odSet).card := by
      dsimp only [ev]
      rw [← hshift, Finset.card_image_of_injective _ (fun a b h => add_right_cancel h)]
    have hallOdd_card : allOdd.card = 3 := by decide
    have hsdiff : (allOdd \ odSet).card = allOdd.card - odSet.card := by
      rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub]
    rw [← hcard_shift, hallOdd_card] at hsdiff
    have hod_le : odSet.card ≤ 3 := by
      have := Finset.card_le_card hsub
      simpa [hallOdd_card] using this
    change ev r + odSet.card = 3
    omega
  have hev_const : ∀ r : ZMod 4, ev r = ev 0 := by
    have hstep : ∀ r : ZMod 4, ev r = ev (r - 1) := by
      intro r
      have h1 := hev_step r
      have h2 := hev_add_od (r - 1)
      omega
    have h1 : ev 1 = ev 0 := by
      have h10 : (1 : ZMod 4) - 1 = 0 := by decide
      simpa [h10] using hstep 1
    have h2 : ev 2 = ev 1 := by
      have h21 : (2 : ZMod 4) - 1 = 1 := by decide
      simpa [h21] using hstep 2
    have h3 : ev 3 = ev 2 := by
      have h32 : (3 : ZMod 4) - 1 = 2 := by decide
      simpa [h32] using hstep 3
    intro r
    fin_cases r
    · rfl
    · exact h1
    · exact h2.trans h1
    · exact h3.trans (h2.trans h1)
  -- Step 5: Total even second coordinates in `P` is both `4 * ev 0` and `6`.
  have htotal_4 : (P.filter (fun p => p.2.val % 2 = 0)).card = 4 * ev 0 := by
    have hpart :
        (P.filter (fun p => p.2.val % 2 = 0)).card = ∑ r : ZMod 4, ev r := by
      have hbiU :
          P.filter (fun p => p.2.val % 2 = 0) =
            Finset.univ.biUnion
              (fun r : ZMod 4 =>
                ((S r).filter (fun s : ZMod 6 => s.val % 2 = 0)).image (fun s => (r, s))) := by
        ext ⟨r, s⟩
        simp [S]
      rw [hbiU, Finset.card_biUnion]
      · refine Finset.sum_congr rfl fun r _ => ?_
        rw [Finset.card_image_of_injective _ (fun a b hab => congrArg Prod.snd hab)]
      · intro r₁ _ r₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro p hp₁ hp₂
        simp only [Finset.mem_image] at hp₁ hp₂
        rcases hp₁ with ⟨s₁, _, rfl⟩
        rcases hp₂ with ⟨s₂, _, heq⟩
        exact hne (congrArg Prod.fst heq).symm
    rw [hpart]
    simp [hev_const]
  have htotal_6 : (P.filter (fun p => p.2.val % 2 = 0)).card = 6 := by
    have hP_even :
        P.filter (fun p => p.2.val % 2 = 0) =
          (Finset.univ.filter (fun x : ZMod 12 => (h x).val % 2 = 0)).image (fun x => φ (x, g x)) := by
      ext p
      simp only [P, hC_eq, Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨⟨⟨x', y'⟩, ⟨x, hxy⟩, rfl⟩, hev_p⟩
        rcases Prod.mk.inj hxy with ⟨rfl, rfl⟩
        refine ⟨x, ?_, rfl⟩
        exact (parity_add_sub_12 x (g x)).mp hev_p
      · rintro ⟨x, hhx, rfl⟩
        refine ⟨⟨(x, g x), ⟨x, rfl⟩, rfl⟩, ?_⟩
        exact (parity_add_sub_12 x (g x)).mpr hhx
    rw [hP_even, Finset.card_image_of_injOn]
    · have hbij_card :
          (Finset.univ.filter (fun x : ZMod 12 => (h x).val % 2 = 0)).card =
            (Finset.univ.filter (fun z : ZMod 12 => z.val % 2 = 0)).card := by
        refine Finset.card_bij (fun x _ => h x) ?_ ?_ ?_
        · intro x hx
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
          exact hx
        · intro x₁ _ x₂ _ heq
          exact hh_bij.1 heq
        · intro z hz
          rcases hh_bij.2 z with ⟨x, rfl⟩
          refine ⟨x, ?_, rfl⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
          exact hz
      rw [hbij_card]
      decide
    · intro x₁ _ x₂ _ hφ_eq
      have heq := hφ_inj_C (hg x₁) (hg x₂) hφ_eq
      exact congrArg Prod.fst heq
  omega

/- ### Theorem 2: `A_plus` does not tile `ZMod 60 × ZMod 12` -/

/-- Difference-set slab condition (eq. 25): `H × (ZMod 5 \ {0}) ⊆ A_tilde - A_tilde`. -/
lemma A_tilde_full_slab (h : H12) (t : ZMod 5) (ht : t ≠ 0) :
    ∃ p₁ ∈ A_tilde, ∃ p₂ ∈ A_tilde, p₁ - p₂ = (h, t) := by
  rcases h with ⟨a, b⟩
  have hV0 : ∀ k : ZMod 12, ((0 : ZMod 12), k) ∈ V₀ := fun k =>
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  have hV1 : ∀ k : ZMod 12, (k, k) ∈ V₁ := fun k =>
    Finset.mem_image.mpr ⟨k, Finset.mem_univ _, rfl⟩
  fin_cases t
  · exact False.elim (ht rfl)
  · refine ⟨(((0 : ZMod 12), b - a), (0 : ZMod 5)), ?_, ((-a, -a), (4 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV0 (b - a)
    · rw [mem_A_tilde_iff]; exact hV1 (-a)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (0 : ZMod 5) - 4 = 1; decide)
  · refine ⟨(((0 : ZMod 12), b - a), (1 : ZMod 5)), ?_, ((-a, -a), (4 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV0 (b - a)
    · rw [mem_A_tilde_iff]; exact hV1 (-a)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (1 : ZMod 5) - 4 = 2; decide)
  · refine ⟨(((0 : ZMod 12), b - a), (2 : ZMod 5)), ?_, ((-a, -a), (4 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV0 (b - a)
    · rw [mem_A_tilde_iff]; exact hV1 (-a)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (2 : ZMod 5) - 4 = 3; decide)
  · refine ⟨((a, a), (4 : ZMod 5)), ?_, (((0 : ZMod 12), a - b), (0 : ZMod 5)), ?_, ?_⟩
    · rw [mem_A_tilde_iff]; exact hV1 a
    · rw [mem_A_tilde_iff]; exact hV0 (a - b)
    · refine Prod.ext (Prod.ext (by simp) (by simp)) (by change (4 : ZMod 5) - 0 = 4; decide)

lemma A_plus_not_tiles :
    ¬ ∃ B : Finset G60_12,
        ∀ g : G60_12, ∃! p : {a // a ∈ A_plus} × {b // b ∈ B}, p.1.1 + p.2.1 = g := by
  rintro ⟨B, hB⟩
  have hT_tilde : Tiles A_tilde (B.image Φ.symm) := Tiles.of_addEquiv Φ hB
  set T := B.image Φ.symm
  -- `T` is nonempty (using representation of `0`).
  rcases hT_tilde 0 with ⟨⟨_, ⟨⟨c₀, t₀⟩, hct₀⟩⟩, _, _⟩
  -- Translate `T` by `-(0, t₀)` so that `(c₀, 0) ∈ T'`.
  let T' : Finset K12_5 := T.image (fun p => p - (0, t₀))
  have hT' : Tiles A_tilde T' := hT_tilde.translate_right (0, t₀)
  have h0T' : (c₀, (0 : ZMod 5)) ∈ T' := by
    refine Finset.mem_image.mpr ⟨(c₀, t₀), hct₀, ?_⟩
    simp
  -- Every element of `T'` has last coordinate `0`.
  have hT'_fiber : ∀ p ∈ T', p.2 = 0 := by
    rintro ⟨c, t⟩ hct
    by_contra ht
    rcases A_tilde_full_slab (c - c₀) t ht with ⟨p₁, hp₁, p₂, hp₂, hpdiff⟩
    have hsum : p₁ + (c₀, (0 : ZMod 5)) = p₂ + (c, t) := by
      have hdiff' : p₁ - p₂ = (c, t) - (c₀, (0 : ZMod 5)) := by
        rw [hpdiff]
        ext <;> simp
      calc
        p₁ + (c₀, (0 : ZMod 5)) = (p₁ - p₂) + p₂ + (c₀, (0 : ZMod 5)) := by abel
        _ = ((c, t) - (c₀, (0 : ZMod 5))) + p₂ + (c₀, (0 : ZMod 5)) := by rw [hdiff']
        _ = p₂ + (c, t) := by abel
    have hct_eq := (hT'.unique_rep hp₁ hp₂ h0T' hct hsum).2
    exact ht (congrArg Prod.snd hct_eq).symm
  -- Project `T'` onto `H12` to obtain a common tiling complement `C` of `V₀, V₁, V₂`.
  let C : Finset H12 := T'.image Prod.fst
  have hmemC : ∀ c : H12, c ∈ C ↔ (c, (0 : ZMod 5)) ∈ T' := by
    intro c
    simp only [C, Finset.mem_image]
    constructor
    · rintro ⟨⟨c', t'⟩, hct', rfl⟩
      have ht0 : t' = 0 := hT'_fiber (c', t') hct'
      simpa [ht0] using hct'
    · intro h0
      exact ⟨(c, 0), h0, rfl⟩
  have hlayer_tiles : ∀ t : ZMod 5, Tiles (V_layer t) C := by
    intro t h
    rcases hT' (h, t) with ⟨⟨⟨⟨a, ta⟩, ha⟩, ⟨⟨c, tc⟩, hc⟩⟩, hac, huniq⟩
    have htc0 : tc = 0 := hT'_fiber (c, tc) hc
    have hta : ta = t := by
      have := congrArg Prod.snd hac
      simpa [htc0] using this
    have ha_layer : a ∈ V_layer t := by
      rw [← mem_A_tilde_iff, ← hta]
      exact ha
    have hc_C : c ∈ C := (hmemC c).mpr (by rwa [← htc0])
    have hac_h : a + c = h := by
      have := congrArg Prod.fst hac
      simpa using this
    refine ⟨(⟨a, ha_layer⟩, ⟨c, hc_C⟩), hac_h, ?_⟩
    rintro ⟨⟨a₁, ha₁⟩, ⟨c₁, hc₁⟩⟩ hsum₁
    have ha₁' : (a₁, t) ∈ A_tilde := (mem_A_tilde_iff a₁ t).mpr ha₁
    have hc₁' : (c₁, (0 : ZMod 5)) ∈ T' := (hmemC c₁).mp hc₁
    have hsum₁' : (a₁, t) + (c₁, (0 : ZMod 5)) = (h, t) := by
      ext <;> simp [hsum₁]
    have heq := huniq (⟨(a₁, t), ha₁'⟩, ⟨(c₁, 0), hc₁'⟩) hsum₁'
    have ha_eq : a₁ = a := congrArg (fun x => x.1.1.1) heq
    have hc_eq : c₁ = c := congrArg (fun x => x.2.1.1) heq
    subst ha_eq; subst hc_eq
    rfl
  exact no_common_complement ⟨C, hlayer_tiles 0, hlayer_tiles 4, hlayer_tiles 3⟩


end FugledeDim2.Finite


namespace FugledeDim2.Transfer

/-
# Finite-to-Infinite Transference (Proposition 2.1 of Tao Zhang, arXiv:2607.15632)

Formalizes:
1. Block lift `A[k]` of a finite subset `A ⊆ ZMod n₁ × ZMod n₂` into `ℤ × ℤ`.
2. Forward spectral transfer: a discrete spectrum `Λ` of `A` lifts to a `ℤ²`-incongruent
   orthogonal frequency set `Λ[k]` of cardinality `|Λ| * k² = |A[k]|`.
3. Quantitative non-tiling transfer: if `A` does not tile `ZMod n₁ × ZMod n₂`, `k ≥ 3`,
   and `8 * n₁ * n₂ < A.card * k`, then `A[k]` does not tile `ℤ × ℤ` by translations.
-/

/-- A finite subset `F ⊆ ℤ × ℤ` tiles `ℤ × ℤ` by translations if there is a translation
set `S ⊆ ℤ × ℤ` such that every `z ∈ ℤ × ℤ` has a unique representation `a + s = z`
with `a ∈ F` and `s ∈ S`. -/
def DiscreteTiles (F : Finset (ℤ × ℤ)) : Prop :=
  ∃ S : Set (ℤ × ℤ), ∀ z : ℤ × ℤ, ∃! p : {a // a ∈ F} × S,
    (p.1.1.1 + p.2.1.1, p.1.1.2 + p.2.1.2) = z

/-- Pointwise block lift sending `(a, j) ∈ (ZMod n₁ × ZMod n₂) × (Fin k × Fin k)` to
`(a₁.val + n₁ * j₁.val, a₂.val + n₂ * j₂.val) ∈ ℤ × ℤ`. -/
def liftPoint (n₁ n₂ : ℕ) {k : ℕ} (a : ZMod n₁ × ZMod n₂) (j : Fin k × Fin k) : ℤ × ℤ :=
  ((a.1.val : ℤ) + (n₁ : ℤ) * (j.1.val : ℤ), (a.2.val : ℤ) + (n₂ : ℤ) * (j.2.val : ℤ))

/-- Block lift `A[k] = A + Q_k ⊆ ℤ × ℤ` of `A ⊆ ZMod n₁ × ZMod n₂`. -/
def liftSet (n₁ n₂ k : ℕ) (A : Finset (ZMod n₁ × ZMod n₂)) : Finset (ℤ × ℤ) :=
  (A ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))).image
    (fun p => liftPoint n₁ n₂ p.1 p.2)

lemma nat_div_mod_inj {n a₁ a₂ j₁ j₂ : ℕ} (hn : 0 < n)
    (ha₁ : a₁ < n) (ha₂ : a₂ < n)
    (h : a₁ + n * j₁ = a₂ + n * j₂) : a₁ = a₂ ∧ j₁ = j₂ := by
  have hmod : (a₁ + n * j₁) % n = (a₂ + n * j₂) % n := congrArg (· % n) h
  rw [Nat.add_mul_mod_self_left, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt ha₁, Nat.mod_eq_of_lt ha₂] at hmod
  refine ⟨hmod, ?_⟩
  rw [hmod] at h
  have hmul : n * j₁ = n * j₂ := Nat.add_left_cancel h
  exact Nat.eq_of_mul_eq_mul_left hn hmul

/-- When `0 < n₁` and `0 < n₂`, the block lift map `(a, j) ↦ liftPoint n₁ n₂ a j` is injective. -/
lemma liftPoint_injective {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) :
    Function.Injective (fun p : (ZMod n₁ × ZMod n₂) × (Fin k × Fin k) =>
      liftPoint n₁ n₂ p.1 p.2) := by
  have : NeZero n₁ := ⟨Nat.ne_of_gt hn₁⟩
  have : NeZero n₂ := ⟨Nat.ne_of_gt hn₂⟩
  rintro ⟨⟨a₁, a₂⟩, ⟨j₁, j₂⟩⟩ ⟨⟨b₁, b₂⟩, ⟨l₁, l₂⟩⟩ h
  simp only [liftPoint, Prod.mk.injEq] at h
  have h1 : a₁.val + n₁ * j₁.val = b₁.val + n₁ * l₁.val := by exact_mod_cast h.1
  have h2 : a₂.val + n₂ * j₂.val = b₂.val + n₂ * l₂.val := by exact_mod_cast h.2
  obtain ⟨ha1, hj1⟩ := nat_div_mod_inj hn₁ (ZMod.val_lt a₁) (ZMod.val_lt b₁) h1
  obtain ⟨ha2, hj2⟩ := nat_div_mod_inj hn₂ (ZMod.val_lt a₂) (ZMod.val_lt b₂) h2
  ext
  · exact ZMod.val_injective n₁ ha1
  · exact ZMod.val_injective n₂ ha2
  · exact hj1
  · exact hj2

/-- Cardinality of the block lift: `|A[k]| = |A| * k²`. -/
lemma card_liftSet {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (A : Finset (ZMod n₁ × ZMod n₂)) :
    (liftSet n₁ n₂ k A).card = A.card * k ^ 2 := by
  unfold liftSet
  rw [Finset.card_image_of_injective _ (liftPoint_injective hn₁ hn₂)]
  simp [Finset.card_product, sq]

/- ### Part (i)-forward: Explicit Spectral Lift -/

/-- Lifted frequency in `[0, 1)²` corresponding to `(u, s) ∈ Λ × (Fin k × Fin k)`. -/
noncomputable def liftFreq (n₁ n₂ k : ℕ) (u : ZMod n₁ × ZMod n₂) (s : Fin k × Fin k) : ℝ × ℝ :=
  (((u.1.val : ℝ) + (s.1.val : ℝ) / k) / n₁, ((u.2.val : ℝ) + (s.2.val : ℝ) / k) / n₂)

lemma liftFreq_coord_bounds {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    (u : ZMod n) (s : Fin k) :
    0 ≤ ((u.val : ℝ) + (s.val : ℝ) / k) / n ∧
    ((u.val : ℝ) + (s.val : ℝ) / k) / n < 1 := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hs_lt : (s.val : ℝ) / k < 1 := by
    rw [div_lt_one hkR]
    exact Nat.cast_lt.mpr s.isLt
  have hu_le : (u.val : ℝ) + 1 ≤ n := by
    have : u.val + 1 ≤ n := ZMod.val_lt u
    exact_mod_cast this
  constructor
  · positivity
  · rw [div_lt_one hnR]
    linarith

lemma liftFreq_coord_mod_eq {n k : ℕ} (hn : 0 < n) (hk : 0 < k)
    {u v : ZMod n} {s t : Fin k} {m : ℤ}
    (hm : ((u.val : ℝ) + (s.val : ℝ) / k) / n - ((v.val : ℝ) + (t.val : ℝ) / k) / n = (m : ℝ)) :
    u = v ∧ s = t := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  have hnR : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have h1 := liftFreq_coord_bounds hn hk u s
  have h2 := liftFreq_coord_bounds hn hk v t
  have hm_gt : (-1 : ℝ) < (m : ℝ) := by linarith
  have hm_lt : (m : ℝ) < 1 := by linarith
  have hm_gtZ : (-1 : ℤ) < m := by exact_mod_cast hm_gt
  have hm_ltZ : m < (1 : ℤ) := by exact_mod_cast hm_lt
  have hm0 : m = 0 := by omega
  rw [hm0, Int.cast_zero, sub_eq_zero] at hm
  have hnum : (u.val : ℝ) + (s.val : ℝ) / k = (v.val : ℝ) + (t.val : ℝ) / k := by
    rwa [div_left_inj' (ne_of_gt hnR)] at hm
  have hmul : (u.val : ℝ) * k + (s.val : ℝ) = (v.val : ℝ) * k + (t.val : ℝ) := by
    have := congrArg (· * (k : ℝ)) hnum
    simp only [add_mul, div_mul_cancel₀ _ (ne_of_gt hkR)] at this
    exact this
  have hnat : s.val + k * u.val = t.val + k * v.val := by
    have hnat' : u.val * k + s.val = v.val * k + t.val := by exact_mod_cast hmul
    linarith
  obtain ⟨hs, hu⟩ := nat_div_mod_inj hk s.isLt t.isLt hnat
  exact ⟨ZMod.val_injective n hu, Fin.ext hs⟩

/-- Distinct lifted frequency indices `(u, s) ≠ (v, t)` have frequencies distinct modulo `ℤ²`. -/
lemma liftFreq_mod_ne {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 0 < k)
    {u v : ZMod n₁ × ZMod n₂} {s t : Fin k × Fin k} (h : (u, s) ≠ (v, t)) :
    ¬ (∃ m : ℤ × ℤ,
      (liftFreq n₁ n₂ k u s).1 - (liftFreq n₁ n₂ k v t).1 = m.1 ∧
      (liftFreq n₁ n₂ k u s).2 - (liftFreq n₁ n₂ k v t).2 = m.2) := by
  rintro ⟨⟨m₁, m₂⟩, hm₁, hm₂⟩
  simp only [liftFreq] at hm₁ hm₂
  obtain ⟨hu₁, hs₁⟩ := liftFreq_coord_mod_eq hn₁ hk hm₁
  obtain ⟨hu₂, hs₂⟩ := liftFreq_coord_mod_eq hn₂ hk hm₂
  apply h
  exact Prod.ext (Prod.ext hu₁ hu₂) (Prod.ext hs₁ hs₂)

lemma geom_sum_exp_fin_eq_zero {k : ℕ} (hk : 0 < k) {a b : Fin k} (hab : a ≠ b) :
    ∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I *
      ((((b.val : ℝ) - (a.val : ℝ)) / k) * (j.val : ℝ))) = 0 := by
  have hkR : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hkC : (k : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hk)
  let ζ : ℂ := Complex.exp (2 * Real.pi * Complex.I * (((b.val : ℝ) - (a.val : ℝ)) / k))
  have hpow : ∀ j : ℕ,
      Complex.exp (2 * Real.pi * Complex.I * ((((b.val : ℝ) - (a.val : ℝ)) / k) * (j : ℝ))) =
      ζ ^ j := by
    intro j
    change Complex.exp _ = (Complex.exp _) ^ j
    rw [← Complex.exp_nat_mul]
    congr 1
    push_cast
    ring
  have hsum : ∑ j : Fin k, Complex.exp (2 * Real.pi * Complex.I *
      ((((b.val : ℝ) - (a.val : ℝ)) / k) * (j.val : ℝ))) = ∑ j ∈ Finset.range k, ζ ^ j := by
    rw [← Fin.sum_univ_eq_sum_range (fun j => ζ ^ j)]
    refine Finset.sum_congr rfl fun j _ => hpow j.val
  rw [hsum]
  have hζ_ne : ζ ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨m, hm⟩ := h1
    have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have hEqC : ((((b.val : ℝ) - (a.val : ℝ)) / k : ℝ) : ℂ) = (m : ℂ) := by
      apply mul_left_cancel₀ h2piI
      calc
        2 * ↑Real.pi * Complex.I * ↑(((b.val : ℝ) - (a.val : ℝ)) / (k : ℝ))
            = ↑m * (2 * ↑Real.pi * Complex.I) := by simpa [mul_assoc] using hm
        _ = 2 * ↑Real.pi * Complex.I * ↑m := by ring
    have hEqR : ((b.val : ℝ) - (a.val : ℝ)) / k = (m : ℝ) := by
      have := congrArg Complex.re hEqC
      simpa using this
    have hb_lt : (b.val : ℝ) < k := Nat.cast_lt.mpr b.isLt
    have ha_lt : (a.val : ℝ) < k := Nat.cast_lt.mpr a.isLt
    have hm_gt : (-1 : ℝ) < (m : ℝ) := by
      rw [← hEqR, lt_div_iff₀ hkR]
      linarith [Nat.cast_nonneg (α := ℝ) b.val]
    have hm_lt : (m : ℝ) < 1 := by
      rw [← hEqR, div_lt_iff₀ hkR]
      linarith [Nat.cast_nonneg (α := ℝ) a.val]
    have hm0 : m = 0 := by
      have hgt : (-1 : ℤ) < m := by exact_mod_cast hm_gt
      have hlt : m < (1 : ℤ) := by exact_mod_cast hm_lt
      omega
    rw [hm0, Int.cast_zero, div_eq_zero_iff] at hEqR
    rcases hEqR with hba | hk0
    · have : b.val = a.val := by exact_mod_cast sub_eq_zero.mp hba
      exact hab (Fin.ext this.symm)
    · linarith
  have hζ_pow : ζ ^ k = 1 := by
    rw [← hpow k]
    have harg : 2 * ↑Real.pi * Complex.I *
        ((((b.val : ℂ) - (a.val : ℂ)) / (k : ℂ)) * (k : ℂ)) =
        (((b.val : ℤ) - (a.val : ℤ) : ℤ) : ℂ) * (2 * ↑Real.pi * Complex.I) := by
      rw [div_mul_cancel₀ _ hkC]
      push_cast
      ring
    simp only [Complex.ofReal_natCast]
    rw [harg]
    exact Complex.exp_int_mul_two_pi_mul_I ((b.val : ℤ) - (a.val : ℤ))
  have hmul : (∑ j ∈ Finset.range k, ζ ^ j) * (ζ - 1) = 0 := by
    rw [geom_sum_mul, hζ_pow, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hζ_ne)

lemma exp_two_pi_I_mul_add_int (x : ℂ) (m : ℤ) :
    Complex.exp (2 * Real.pi * Complex.I * (x + m)) =
    Complex.exp (2 * Real.pi * Complex.I * x) := by
  rw [mul_add, Complex.exp_add]
  have h1 : Complex.exp (2 * Real.pi * Complex.I * (m : ℂ)) = 1 := by
    rw [mul_comm]
    exact Complex.exp_int_mul_two_pi_mul_I m
  rw [h1, mul_one]

/-- Orthogonality of lifted frequencies on `A[k]`, valid for every `k ≥ 1`. -/
lemma liftFreq_orth {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 0 < k)
    {A Λ : Finset (ZMod n₁ × ZMod n₂)}
    (h_orth : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
      ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂) * (a.2.val : ℝ))) = 0)
    {u v : ZMod n₁ × ZMod n₂} (hu : u ∈ Λ) (hv : v ∈ Λ)
    {s t : Fin k × Fin k} (hne : (u, s) ≠ (v, t)) :
    ∑ x ∈ liftSet n₁ n₂ k A,
      Complex.exp (2 * Real.pi * Complex.I *
        (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * (x.1 : ℝ) +
         ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * (x.2 : ℝ))) = 0 := by
  have hn₁R : (n₁ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₁)
  have hn₂R : (n₂ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn₂)
  unfold liftSet
  rw [Finset.sum_image (fun p _ q _ hpq => liftPoint_injective hn₁ hn₂ hpq)]
  rw [Finset.sum_product]
  simp_rw [Finset.sum_product]
  let Δ₁ : ℝ := (liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1
  let Δ₂ : ℝ := (liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2
  have hsplit : ∀ (a : ZMod n₁ × ZMod n₂) (j₁ j₂ : Fin k),
      Complex.exp (2 * Real.pi * Complex.I *
        (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
         ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ))) =
      Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ))) *
      Complex.exp (2 * Real.pi * Complex.I *
        ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ))) := by
    intro a j₁ j₂
    let m : ℤ := ((v.1.val : ℤ) - (u.1.val : ℤ)) * (j₁.val : ℤ) +
                 ((v.2.val : ℤ) - (u.2.val : ℤ)) * (j₂.val : ℤ)
    have hphase :
        (((liftFreq n₁ n₂ k v t).1 : ℂ) - ((liftFreq n₁ n₂ k u s).1 : ℂ)) *
          ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℂ) +
        (((liftFreq n₁ n₂ k v t).2 : ℂ) - ((liftFreq n₁ n₂ k u s).2 : ℂ)) *
          ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℂ) =
        (((Δ₁ : ℂ) * (a.1.val : ℂ) + (Δ₂ : ℂ) * (a.2.val : ℂ)) +
         ((((t.1.val : ℂ) - (s.1.val : ℂ)) / (k : ℂ)) * (j₁.val : ℂ)) +
         ((((t.2.val : ℂ) - (s.2.val : ℂ)) / (k : ℂ)) * (j₂.val : ℂ))) + (m : ℂ) := by
      have hR : Δ₁ * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
          Δ₂ * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ) =
          (Δ₁ * (a.1.val : ℝ) + Δ₂ * (a.2.val : ℝ) +
           (((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ) +
           (((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)) + (m : ℝ) := by
        simp only [Δ₁, Δ₂, liftFreq, liftPoint, m]
        push_cast
        field_simp [hn₁R, hn₂R]
        ring
      have hC := congrArg Complex.ofReal hR
      simpa only [Δ₁, Δ₂, Complex.ofReal_add, Complex.ofReal_sub, Complex.ofReal_mul,
        Complex.ofReal_div, Complex.ofReal_intCast, Complex.ofReal_natCast] using hC
    have hexp_eq :
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((liftFreq n₁ n₂ k v t).1 : ℂ) - ((liftFreq n₁ n₂ k u s).1 : ℂ)) *
            ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℂ) +
           (((liftFreq n₁ n₂ k v t).2 : ℂ) - ((liftFreq n₁ n₂ k u s).2 : ℂ)) *
            ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℂ))) =
        Complex.exp (2 * ↑Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℂ) + (Δ₂ : ℂ) * (a.2.val : ℂ))) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((t.1.val : ℂ) - (s.1.val : ℂ)) / (k : ℂ)) * (j₁.val : ℂ))) *
        Complex.exp (2 * ↑Real.pi * Complex.I *
          ((((t.2.val : ℂ) - (s.2.val : ℂ)) / (k : ℂ)) * (j₂.val : ℂ))) := by
      rw [hphase, exp_two_pi_I_mul_add_int]
      simp only [mul_add, Complex.exp_add]
    simpa only [Complex.ofReal_intCast, Complex.ofReal_natCast] using hexp_eq
  have hfactor :
      ∑ a ∈ A, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
        Complex.exp (2 * Real.pi * Complex.I *
          (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
           ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ))) =
      (∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ)))) *
      (∑ j₁ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
        ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ)))) *
      (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
        ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
    calc
      ∑ a ∈ A, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
          Complex.exp (2 * Real.pi * Complex.I *
            (((liftFreq n₁ n₂ k v t).1 - (liftFreq n₁ n₂ k u s).1) * ((liftPoint n₁ n₂ a (j₁, j₂)).1 : ℝ) +
             ((liftFreq n₁ n₂ k v t).2 - (liftFreq n₁ n₂ k u s).2) * ((liftPoint n₁ n₂ a (j₁, j₂)).2 : ℝ)))
          = ∑ a ∈ A, ∑ j₁ : Fin k, ∑ j₂ : Fin k,
              Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ))) *
              Complex.exp (2 * Real.pi * Complex.I *
                ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ))) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun j₁ _ =>
                Finset.sum_congr rfl fun j₂ _ => hsplit a j₁ j₂
      _ = ∑ a ∈ A, ∑ j₁ : Fin k,
            (Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
             Complex.exp (2 * Real.pi * Complex.I *
               ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ)))) *
            (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
              ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
            refine Finset.sum_congr rfl fun a _ =>
              Finset.sum_congr rfl fun j₁ _ => (Finset.mul_sum _ _ _).symm
      _ = ∑ a ∈ A,
            (Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ))) *
             (∑ j₁ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
               ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ))))) *
            (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
              ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
            refine Finset.sum_congr rfl fun a _ => ?_
            rw [← Finset.sum_mul, ← Finset.mul_sum]
      _ = (∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I * ((Δ₁ : ℂ) * (a.1.val : ℝ) + (Δ₂ : ℂ) * (a.2.val : ℝ)))) *
          (∑ j₁ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
            ((((t.1.val : ℝ) - (s.1.val : ℝ)) / k) * (j₁.val : ℝ)))) *
          (∑ j₂ : Fin k, Complex.exp (2 * Real.pi * Complex.I *
            ((((t.2.val : ℝ) - (s.2.val : ℝ)) / k) * (j₂.val : ℝ)))) := by
            rw [← Finset.sum_mul, ← Finset.sum_mul]
  rw [hfactor]
  by_cases hs1 : s.1 = t.1
  · by_cases hs2 : s.2 = t.2
    · have hst : s = t := Prod.ext hs1 hs2
      have huv : u ≠ v := fun h => hne (Prod.ext h hst)
      have hΔ₁ : (Δ₁ : ℂ) = (((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁ : ℂ) := by
        have : Δ₁ = ((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁ := by
          simp only [Δ₁, liftFreq, hs1]; ring
        rw [this]
        push_cast
        rfl
      have hΔ₂ : (Δ₂ : ℂ) = (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂ : ℂ) := by
        have : Δ₂ = ((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂ := by
          simp only [Δ₂, liftFreq, hs2]; ring
        rw [this]
        push_cast
        rfl
      rw [hΔ₁, hΔ₂, h_orth u hu v hv huv, zero_mul, zero_mul]
    · rw [geom_sum_exp_fin_eq_zero hk hs2, mul_zero]
  · rw [geom_sum_exp_fin_eq_zero hk hs1, mul_zero, zero_mul]

/-- Bundled forward spectral transfer conditions for `A[k]` and `Λ[k]`. -/
lemma lift_spectral_conditions {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 0 < k)
    {A Λ : Finset (ZMod n₁ × ZMod n₂)} (hcard : Λ.card = A.card)
    (h_orth : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
      ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂) * (a.2.val : ℝ))) = 0) :
    (Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k)))).card =
      (liftSet n₁ n₂ k A).card ∧
    (∀ p ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
     ∀ q ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
       p ≠ q →
       ¬ (∃ m : ℤ × ℤ,
         (liftFreq n₁ n₂ k p.1 p.2).1 - (liftFreq n₁ n₂ k q.1 q.2).1 = m.1 ∧
         (liftFreq n₁ n₂ k p.1 p.2).2 - (liftFreq n₁ n₂ k q.1 q.2).2 = m.2)) ∧
    (∀ p ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
     ∀ q ∈ Λ ×ˢ ((Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))),
       p ≠ q →
       ∑ x ∈ liftSet n₁ n₂ k A,
         Complex.exp (2 * Real.pi * Complex.I *
           (((liftFreq n₁ n₂ k q.1 q.2).1 - (liftFreq n₁ n₂ k p.1 p.2).1) * (x.1 : ℝ) +
            ((liftFreq n₁ n₂ k q.1 q.2).2 - (liftFreq n₁ n₂ k p.1 p.2).2) * (x.2 : ℝ))) = 0) := by
  refine ⟨?_, ?_, ?_⟩
  · rw [card_liftSet hn₁ hn₂ A, ← hcard]
    simp [Finset.card_product, sq]
  · intro p _ q _ hpq
    exact liftFreq_mod_ne hn₁ hn₂ hk hpq
  · intro p hp q hq hpq
    rw [Finset.mem_product] at hp hq
    exact liftFreq_orth hn₁ hn₂ hk h_orth hp.1 hq.1 hpq

/- ### Part (ii)-converse: Quantitative Non-Tiling Transfer -/

noncomputable def rect (x₀ x₁ y₀ y₁ : ℤ) : Finset (ℤ × ℤ) :=
  Finset.Ico x₀ x₁ ×ˢ Finset.Ico y₀ y₁

lemma mem_rect {x₀ x₁ y₀ y₁ : ℤ} {z : ℤ × ℤ} :
    z ∈ rect x₀ x₁ y₀ y₁ ↔ (x₀ ≤ z.1 ∧ z.1 < x₁) ∧ (y₀ ≤ z.2 ∧ z.2 < y₁) := by
  simp [rect, Finset.mem_product, Finset.mem_Ico]

lemma card_rect (x₀ x₁ y₀ y₁ : ℤ) :
    (rect x₀ x₁ y₀ y₁).card = (x₁ - x₀).toNat * (y₁ - y₀).toNat := by
  simp [rect, Finset.card_product, Int.card_Ico]

def modL (n₁ n₂ : ℕ) (z : ℤ × ℤ) : ZMod n₁ × ZMod n₂ :=
  ((z.1 : ZMod n₁), (z.2 : ZMod n₂))

lemma modL_add (n₁ n₂ : ℕ) (z w : ℤ × ℤ) :
    modL n₁ n₂ (z + w) = modL n₁ n₂ z + modL n₁ n₂ w := by
  simp [modL]

lemma modL_sub (n₁ n₂ : ℕ) (z w : ℤ × ℤ) :
    modL n₁ n₂ (z - w) = modL n₁ n₂ z - modL n₁ n₂ w := by
  simp [modL]

lemma mem_liftSet_iff {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂)
    (A : Finset (ZMod n₁ × ZMod n₂)) (z : ℤ × ℤ) :
    z ∈ liftSet n₁ n₂ k A ↔
    z ∈ rect 0 ((k * n₁ : ℕ) : ℤ) 0 ((k * n₂ : ℕ) : ℤ) ∧ modL n₁ n₂ z ∈ A := by
  have : NeZero n₁ := ⟨Nat.ne_of_gt hn₁⟩
  have : NeZero n₂ := ⟨Nat.ne_of_gt hn₂⟩
  constructor
  · intro hz
    unfold liftSet at hz
    rw [Finset.mem_image] at hz
    rcases hz with ⟨⟨a, ⟨j₁, j₂⟩⟩, hp, rfl⟩
    rw [Finset.mem_product] at hp
    constructor
    · rw [mem_rect]
      simp only [liftPoint]
      have ha1 : a.1.val < n₁ := ZMod.val_lt a.1
      have ha2 : a.2.val < n₂ := ZMod.val_lt a.2
      have hj1 : j₁.val + 1 ≤ k := j₁.isLt
      have hj2 : j₂.val + 1 ≤ k := j₂.isLt
      constructor
      · constructor
        · positivity
        · have : a.1.val + n₁ * j₁.val < k * n₁ := by nlinarith
          exact_mod_cast this
      · constructor
        · positivity
        · have : a.2.val + n₂ * j₂.val < k * n₂ := by nlinarith
          exact_mod_cast this
    · have hmod : modL n₁ n₂ (liftPoint n₁ n₂ a (j₁, j₂)) = a := by
        ext <;> simp [modL, liftPoint]
      rw [hmod]
      exact hp.1
  · rintro ⟨hzrect, hmod⟩
    rw [mem_rect] at hzrect
    rcases hzrect with ⟨⟨hz1_ge, hz1_lt⟩, ⟨hz2_ge, hz2_lt⟩⟩
    have hz1_nat : z.1.toNat < k * n₁ := by omega
    have hz2_nat : z.2.toNat < k * n₂ := by omega
    have hj1_lt : z.1.toNat / n₁ < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    have hj2_lt : z.2.toNat / n₂ < k := Nat.div_lt_of_lt_mul (by rwa [mul_comm])
    unfold liftSet
    rw [Finset.mem_image]
    refine ⟨(modL n₁ n₂ z, (⟨z.1.toNat / n₁, hj1_lt⟩, ⟨z.2.toNat / n₂, hj2_lt⟩)), ?_, ?_⟩
    · simp [Finset.mem_product, hmod]
    · ext
      · simp only [liftPoint, modL]
        have hz1_eq : (z.1 : ZMod n₁) = (z.1.toNat : ZMod n₁) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hz1_ge]
        rw [hz1_eq, ZMod.val_natCast]
        have hdm : z.1.toNat % n₁ + n₁ * (z.1.toNat / n₁) = z.1.toNat := Nat.mod_add_div _ _
        have : ((z.1.toNat % n₁ : ℕ) : ℤ) + (n₁ : ℤ) * ((z.1.toNat / n₁ : ℕ) : ℤ) =
            (z.1.toNat : ℤ) := by exact_mod_cast hdm
        rw [this, Int.toNat_of_nonneg hz1_ge]
      · simp only [liftPoint, modL]
        have hz2_eq : (z.2 : ZMod n₂) = (z.2.toNat : ZMod n₂) := by
          rw [← Int.cast_natCast, Int.toNat_of_nonneg hz2_ge]
        rw [hz2_eq, ZMod.val_natCast]
        have hdm : z.2.toNat % n₂ + n₂ * (z.2.toNat / n₂) = z.2.toNat := Nat.mod_add_div _ _
        have : ((z.2.toNat % n₂ : ℕ) : ℤ) + (n₂ : ℤ) * ((z.2.toNat / n₂ : ℕ) : ℤ) =
            (z.2.toNat : ℤ) := by exact_mod_cast hdm
        rw [this, Int.toNat_of_nonneg hz2_ge]

lemma exists_rep_in_Ico {n : ℕ} (hn : 0 < n) (x₀ : ℤ) (g : ZMod n) :
    ∃ z : ℤ, x₀ ≤ z ∧ z < x₀ + n ∧ (z : ZMod n) = g := by
  have : NeZero n := ⟨Nat.ne_of_gt hn⟩
  let r : ZMod n := g - (x₀ : ZMod n)
  refine ⟨x₀ + (r.val : ℤ), by omega, ?_, ?_⟩
  · have : r.val < n := ZMod.val_lt r
    omega
  · push_cast
    rw [ZMod.natCast_zmod_val]
    simp [r]

lemma exists_large_N {n₁ n₂ k c : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 3 ≤ k)
    (hα : 8 * n₁ * n₂ < c * k) :
    ∃ N : ℕ, k * n₁ < N ∧ k * n₂ < N ∧
      (8 * n₁ * n₂) * (N + 2 * k * n₁) * (N + 2 * k * n₂) <
      (c * k) * (N - n₁) * (N - n₂) := by
  let M : ℕ := 8 * n₁ * n₂
  let L : ℕ := (M + 1) * (2 * k + 1) * (n₁ + n₂)
  let N : ℕ := 2 * L + 1
  have hkn₁ : k * n₁ < N := by
    have hL : k * n₁ ≤ L := by
      have h1 : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h2 : k ≤ 2 * k + 1 := by omega
      have h3 : n₁ ≤ n₁ + n₂ := Nat.le_add_right _ _
      calc
        k * n₁ = 1 * k * n₁ := by ring
        _ ≤ (M + 1) * (2 * k + 1) * (n₁ + n₂) := by gcongr
    omega
  have hkn₂ : k * n₂ < N := by
    have hL : k * n₂ ≤ L := by
      have h1 : 1 ≤ M + 1 := Nat.succ_le_succ (Nat.zero_le _)
      have h2 : k ≤ 2 * k + 1 := by omega
      have h3 : n₂ ≤ n₁ + n₂ := Nat.le_add_left _ _
      calc
        k * n₂ = 1 * k * n₂ := by ring
        _ ≤ (M + 1) * (2 * k + 1) * (n₁ + n₂) := by gcongr
    omega
  have hn₁_le : n₁ ≤ N := by nlinarith
  have hn₂_le : n₂ ≤ N := by nlinarith
  refine ⟨N, hkn₁, hkn₂, ?_⟩
  have hck : M + 1 ≤ c * k := hα
  suffices hstep : M * (N + 2 * k * n₁) * (N + 2 * k * n₂) <
      (M + 1) * (N - n₁) * (N - n₂) by
    have hmono : (M + 1) * (N - n₁) * (N - n₂) ≤ (c * k) * (N - n₁) * (N - n₂) := by gcongr
    exact lt_of_lt_of_le hstep hmono
  zify [hn₁_le, hn₂_le]
  have hlin : ((M : ℤ) * (2 * (k : ℤ) + 1) + 1) * ((n₁ : ℤ) + (n₂ : ℤ)) ≤ (L : ℤ) := by
    have : (M : ℤ) * (2 * (k : ℤ) + 1) + 1 ≤ ((M : ℤ) + 1) * (2 * (k : ℤ) + 1) := by nlinarith
    have hnn : (0 : ℤ) ≤ (n₁ : ℤ) + (n₂ : ℤ) := by positivity
    calc
      ((M : ℤ) * (2 * (k : ℤ) + 1) + 1) * ((n₁ : ℤ) + (n₂ : ℤ))
          ≤ ((M : ℤ) + 1) * (2 * (k : ℤ) + 1) * ((n₁ : ℤ) + (n₂ : ℤ)) :=
        mul_le_mul_of_nonneg_right this hnn
      _ = (L : ℤ) := by push_cast [L]; ring
  have hconst : 4 * (M : ℤ) * (k : ℤ) ^ 2 * (n₁ : ℤ) * (n₂ : ℤ) ≤ (L : ℤ) ^ 2 := by
    have h1 : (M : ℤ) ≤ ((M : ℤ) + 1) ^ 2 := by nlinarith
    have h2 : 4 * (k : ℤ) ^ 2 ≤ (2 * (k : ℤ) + 1) ^ 2 := by nlinarith
    have h3 : (n₁ : ℤ) * (n₂ : ℤ) ≤ ((n₁ : ℤ) + (n₂ : ℤ)) ^ 2 := by nlinarith
    have h12 : (M : ℤ) * (4 * (k : ℤ) ^ 2) ≤ ((M : ℤ) + 1) ^ 2 * (2 * (k : ℤ) + 1) ^ 2 :=
      mul_le_mul h1 h2 (by positivity) (by positivity)
    have h123 : (M : ℤ) * (4 * (k : ℤ) ^ 2) * ((n₁ : ℤ) * (n₂ : ℤ)) ≤
        ((M : ℤ) + 1) ^ 2 * (2 * (k : ℤ) + 1) ^ 2 * ((n₁ : ℤ) + (n₂ : ℤ)) ^ 2 :=
      mul_le_mul h12 h3 (by positivity) (by positivity)
    calc
      4 * (M : ℤ) * (k : ℤ) ^ 2 * (n₁ : ℤ) * (n₂ : ℤ)
          = (M : ℤ) * (4 * (k : ℤ) ^ 2) * ((n₁ : ℤ) * (n₂ : ℤ)) := by ring
      _ ≤ ((M : ℤ) + 1) ^ 2 * (2 * (k : ℤ) + 1) ^ 2 * ((n₁ : ℤ) + (n₂ : ℤ)) ^ 2 := h123
      _ = (L : ℤ) ^ 2 := by push_cast [L]; ring
  have hN : (N : ℤ) = 2 * (L : ℤ) + 1 := by push_cast [N]; ring
  have hN_nn : (0 : ℤ) ≤ (N : ℤ) := by positivity
  have hprod_nn : (0 : ℤ) ≤ ((M : ℤ) + 1) * (n₁ : ℤ) * (n₂ : ℤ) := by positivity
  have hdiff : ((M : ℤ) + 1) * ((N : ℤ) - (n₁ : ℤ)) * ((N : ℤ) - (n₂ : ℤ)) -
      (M : ℤ) * ((N : ℤ) + 2 * (k : ℤ) * (n₁ : ℤ)) * ((N : ℤ) + 2 * (k : ℤ) * (n₂ : ℤ)) =
      (N : ℤ) ^ 2 - (((M : ℤ) * (2 * (k : ℤ) + 1) + 1) * ((n₁ : ℤ) + (n₂ : ℤ))) * (N : ℤ) +
      ((M : ℤ) + 1) * (n₁ : ℤ) * (n₂ : ℤ) -
      4 * (M : ℤ) * (k : ℤ) ^ 2 * (n₁ : ℤ) * (n₂ : ℤ) := by ring
  nlinarith

/-- Quantitative non-tiling transference (Proposition 2.1(ii)-converse):
if `A ⊆ ZMod n₁ × ZMod n₂` does not tile `ZMod n₁ × ZMod n₂`, `k ≥ 3`, and
`8 * n₁ * n₂ < A.card * k`, then `A[k]` does not tile `ℤ × ℤ`. -/
lemma not_discreteTiles_liftSet {n₁ n₂ k : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk : 3 ≤ k)
    {A : Finset (ZMod n₁ × ZMod n₂)} (hA_nonempty : A.Nonempty)
    (hα : 8 * n₁ * n₂ < A.card * k)
    (hnot : ¬ ∃ B : Finset (ZMod n₁ × ZMod n₂),
      ∀ g : ZMod n₁ × ZMod n₂, ∃! p : {a // a ∈ A} × {b // b ∈ B}, p.1.1 + p.2.1 = g) :
    ¬ DiscreteTiles (liftSet n₁ n₂ k A) := by
  classical
  rintro ⟨S, hS⟩
  let F : Finset (ℤ × ℤ) := liftSet n₁ n₂ k A
  let R_k : Finset (ℤ × ℤ) := rect 0 ((k * n₁ : ℕ) : ℤ) 0 ((k * n₂ : ℕ) : ℤ)
  have hF_sub_Rk : ∀ f ∈ F, f ∈ R_k := fun f hf => (mem_liftSet_iff hn₁ hn₂ A f).mp hf |>.1
  have hF_card : F.card = A.card * k ^ 2 := card_liftSet hn₁ hn₂ A
  -- Step 1: choose large N
  obtain ⟨N, hkn₁, hkn₂, hN_ineq⟩ := exists_large_N hn₁ hn₂ hk hα
  have hn₁_le : n₁ ≤ N := by nlinarith
  have hn₂_le : n₂ ≤ N := by nlinarith
  -- Step 2: define C_N and SigmaN
  let C_N : Finset (ℤ × ℤ) := rect 0 (N : ℤ) 0 (N : ℤ)
  let B_box : Finset (ℤ × ℤ) :=
    rect (-((k * n₁ : ℕ) : ℤ)) (N : ℤ) (-((k * n₂ : ℕ) : ℤ)) (N : ℤ)
  let SigmaN : Finset (ℤ × ℤ) :=
    B_box.filter (fun σ => σ ∈ S ∧ (F.image (σ + ·) ∩ C_N).Nonempty)
  have hmem_SigmaN : ∀ σ : ℤ × ℤ, σ ∈ SigmaN ↔ σ ∈ S ∧ (F.image (σ + ·) ∩ C_N).Nonempty := by
    intro σ
    simp only [SigmaN, Finset.mem_filter, and_iff_right_iff_imp]
    rintro ⟨_, ⟨z, hz⟩⟩
    rw [Finset.mem_inter, Finset.mem_image] at hz
    rcases hz with ⟨⟨f, hf, rfl⟩, hzC⟩
    have hfR := hF_sub_Rk f hf
    rw [mem_rect] at hfR hzC ⊢
    simp only [Prod.fst_add, Prod.snd_add] at hzC
    omega
  -- Step 3: counting bound on SigmaN
  let E_N : Finset (ℤ × ℤ) :=
    rect (-((k * n₁ : ℕ) : ℤ)) ((N + k * n₁ : ℕ) : ℤ)
         (-((k * n₂ : ℕ) : ℤ)) ((N + k * n₂ : ℕ) : ℤ)
  have hSigmaN_sub_EN : SigmaN.biUnion (fun σ => F.image (σ + ·)) ⊆ E_N := by
    intro z hz
    rw [Finset.mem_biUnion] at hz
    rcases hz with ⟨σ, hσ, hz⟩
    rw [Finset.mem_image] at hz
    rcases hz with ⟨f, hf, rfl⟩
    have hσB : σ ∈ B_box := (Finset.mem_filter.mp hσ).1
    have hfR := hF_sub_Rk f hf
    rw [mem_rect] at hσB hfR ⊢
    simp only [Prod.fst_add, Prod.snd_add]
    push_cast
    omega
  have hSigmaN_disj : (SigmaN : Set (ℤ × ℤ)).PairwiseDisjoint (fun σ => F.image (σ + ·)) := by
    intro σ₁ hσ₁ σ₂ hσ₂ hne
    show Disjoint (F.image (σ₁ + ·)) (F.image (σ₂ + ·))
    rw [Finset.disjoint_left]
    intro z hz₁ hz₂
    rw [Finset.mem_image] at hz₁ hz₂
    rcases hz₁ with ⟨f₁, hf₁, rfl⟩
    rcases hz₂ with ⟨f₂, hf₂, hEq⟩
    have hσ₁S : σ₁ ∈ S := ((hmem_SigmaN σ₁).mp hσ₁).1
    have hσ₂S : σ₂ ∈ S := ((hmem_SigmaN σ₂).mp hσ₂).1
    have huniq := (hS (σ₁ + f₁)).unique
      (y₁ := (⟨f₁, hf₁⟩, ⟨σ₁, hσ₁S⟩))
      (y₂ := (⟨f₂, hf₂⟩, ⟨σ₂, hσ₂S⟩))
      (by ext <;> simp [add_comm])
      (by
        have hEq' : (f₂.1 + σ₂.1, f₂.2 + σ₂.2) = (σ₁.1 + f₁.1, σ₁.2 + f₁.2) := by
          have := congrArg Prod.fst hEq
          have := congrArg Prod.snd hEq
          simp only [Prod.fst_add, Prod.snd_add] at *
          ext <;> omega
        exact hEq')
    have : σ₁ = σ₂ := congrArg (fun p => p.2.1) huniq
    exact hne this
  have hSigmaN_card_bound :
      SigmaN.card * (A.card * k ^ 2) ≤ (N + 2 * k * n₁) * (N + 2 * k * n₂) := by
    have h1 : (SigmaN.biUnion (fun σ => F.image (σ + ·))).card ≤ E_N.card :=
      Finset.card_le_card hSigmaN_sub_EN
    rw [Finset.card_biUnion hSigmaN_disj] at h1
    have h2 : ∑ σ ∈ SigmaN, (F.image (σ + ·)).card = SigmaN.card * F.card := by
      have : ∀ σ ∈ SigmaN, (F.image (σ + ·)).card = F.card := fun σ _ =>
        Finset.card_image_of_injective F (add_right_injective σ)
      rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul]
    rw [h2, hF_card] at h1
    have hE_card : E_N.card = (N + 2 * k * n₁) * (N + 2 * k * n₂) := by
      rw [card_rect]
      have hx : (((N + k * n₁ : ℕ) : ℤ) - -((k * n₁ : ℕ) : ℤ)).toNat = N + 2 * k * n₁ := by
        have h : ((N + k * n₁ : ℕ) : ℤ) - -((k * n₁ : ℕ) : ℤ) = ((N + 2 * k * n₁ : ℕ) : ℤ) := by
          push_cast; ring
        rw [h, Int.toNat_natCast]
      have hy : (((N + k * n₂ : ℕ) : ℤ) - -((k * n₂ : ℕ) : ℤ)).toNat = N + 2 * k * n₂ := by
        have h : ((N + k * n₂ : ℕ) : ℤ) - -((k * n₂ : ℕ) : ℤ) = ((N + 2 * k * n₂ : ℕ) : ℤ) := by
          push_cast; ring
        rw [h, Int.toNat_natCast]
      rw [hx, hy]
    rwa [hE_card] at h1
  -- Step 4: boundary ring R_ring and uncovered corner x ∈ D_N \ bad
  let outer : Finset (ℤ × ℤ) :=
    rect (-(n₁ : ℤ)) (((k + 1) * n₁ : ℕ) : ℤ) (-(n₂ : ℤ)) (((k + 1) * n₂ : ℕ) : ℤ)
  let inner : Finset (ℤ × ℤ) :=
    rect (n₁ : ℤ) (((k - 1) * n₁ : ℕ) : ℤ) (n₂ : ℤ) (((k - 1) * n₂ : ℕ) : ℤ)
  let R_ring : Finset (ℤ × ℤ) := outer \ inner
  have hinner_sub : inner ⊆ outer := by
    intro z hz
    rw [mem_rect] at hz ⊢
    have h1 : (k - 1) * n₁ ≤ (k + 1) * n₁ := Nat.mul_le_mul_right n₁ (by omega)
    have h2 : (k - 1) * n₂ ≤ (k + 1) * n₂ := Nat.mul_le_mul_right n₂ (by omega)
    omega
  have hR_ring_card : R_ring.card = 8 * k * n₁ * n₂ := by
    rw [Finset.card_sdiff_of_subset hinner_sub, card_rect, card_rect]
    have hx_out : ((((k + 1) * n₁ : ℕ) : ℤ) - -(n₁ : ℤ)).toNat = (k + 2) * n₁ := by
      have h : (((k + 1) * n₁ : ℕ) : ℤ) - -(n₁ : ℤ) = (((k + 2) * n₁ : ℕ) : ℤ) := by
        push_cast; ring
      rw [h, Int.toNat_natCast]
    have hy_out : ((((k + 1) * n₂ : ℕ) : ℤ) - -(n₂ : ℤ)).toNat = (k + 2) * n₂ := by
      have h : (((k + 1) * n₂ : ℕ) : ℤ) - -(n₂ : ℤ) = (((k + 2) * n₂ : ℕ) : ℤ) := by
        push_cast; ring
      rw [h, Int.toNat_natCast]
    have hx_in : ((((k - 1) * n₁ : ℕ) : ℤ) - (n₁ : ℤ)).toNat = (k - 2) * n₁ := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul : (k - 1) * n₁ = (k - 2) * n₁ + n₁ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      omega
    have hy_in : ((((k - 1) * n₂ : ℕ) : ℤ) - (n₂ : ℤ)).toNat = (k - 2) * n₂ := by
      have hk1 : 1 ≤ k - 1 := by omega
      have hmul : (k - 1) * n₂ = (k - 2) * n₂ + n₂ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      omega
    rw [hx_out, hy_out, hx_in, hy_in]
    have hsub : (k + 2) * n₁ * ((k + 2) * n₂) - (k - 2) * n₁ * ((k - 2) * n₂) =
        8 * k * n₁ * n₂ := by
      zify [show (k - 2) * n₁ * ((k - 2) * n₂) ≤ (k + 2) * n₁ * ((k + 2) * n₂) by
        gcongr <;> omega, show 2 ≤ k by omega]
      ring
    exact hsub
  let D_N : Finset (ℤ × ℤ) := rect 0 ((N - n₁ : ℕ) : ℤ) 0 ((N - n₂ : ℕ) : ℤ)
  have hD_card : D_N.card = (N - n₁) * (N - n₂) := by
    rw [card_rect]
    simp
  let bad : Finset (ℤ × ℤ) := SigmaN.biUnion (fun σ => R_ring.image (σ + ·))
  have hbad_lt_D : bad.card < D_N.card := by
    have hbad_le : bad.card ≤ SigmaN.card * R_ring.card := by
      calc
        bad.card ≤ ∑ σ ∈ SigmaN, (R_ring.image (σ + ·)).card := Finset.card_biUnion_le
        _ ≤ ∑ _σ ∈ SigmaN, R_ring.card :=
          Finset.sum_le_sum fun σ _ => Finset.card_image_le
        _ = SigmaN.card * R_ring.card := by simp
    rw [hR_ring_card] at hbad_le
    have hAk_pos : 0 < A.card * k := Nat.mul_pos hA_nonempty.card_pos (by omega)
    apply Nat.lt_of_mul_lt_mul_right (a := A.card * k)
    calc
      bad.card * (A.card * k)
          ≤ (SigmaN.card * (8 * k * n₁ * n₂)) * (A.card * k) := Nat.mul_le_mul_right _ hbad_le
      _ = (SigmaN.card * (A.card * k ^ 2)) * (8 * n₁ * n₂) := by ring
      _ ≤ ((N + 2 * k * n₁) * (N + 2 * k * n₂)) * (8 * n₁ * n₂) :=
          Nat.mul_le_mul_right _ hSigmaN_card_bound
      _ = (8 * n₁ * n₂) * (N + 2 * k * n₁) * (N + 2 * k * n₂) := by ring
      _ < (A.card * k) * (N - n₁) * (N - n₂) := hN_ineq
      _ = D_N.card * (A.card * k) := by rw [hD_card]; ring
  have huncovered : (D_N \ bad).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : D_N ⊆ bad := Finset.sdiff_eq_empty_iff_subset.mp hemp
    exact not_lt.mpr (Finset.card_le_card hsub) hbad_lt_D
  obtain ⟨x, hx⟩ := huncovered
  rw [Finset.mem_sdiff] at hx
  rcases hx with ⟨hxD, hxbad⟩
  -- Step 5: P_x, I_x, B_x and direct factorization
  let P_x : Finset (ℤ × ℤ) := rect x.1 (x.1 + (n₁ : ℤ)) x.2 (x.2 + (n₂ : ℤ))
  have hPx_sub_CN : P_x ⊆ C_N := by
    intro z hz
    rw [mem_rect] at hz hxD ⊢
    omega
  let I_x : Finset (ℤ × ℤ) := SigmaN.filter (fun σ => (F.image (σ + ·) ∩ P_x).Nonempty)
  have hmem_Ix : ∀ σ : ℤ × ℤ, σ ∈ I_x ↔ σ ∈ S ∧ (F.image (σ + ·) ∩ P_x).Nonempty := by
    intro σ
    simp only [I_x, Finset.mem_filter, hmem_SigmaN]
    constructor
    · rintro ⟨⟨hσS, _⟩, hne⟩; exact ⟨hσS, hne⟩
    · rintro ⟨hσS, ⟨w, hw⟩⟩
      rw [Finset.mem_inter] at hw
      exact ⟨⟨hσS, ⟨w, Finset.mem_inter.mpr ⟨hw.1, hPx_sub_CN hw.2⟩⟩⟩,
             ⟨w, Finset.mem_inter.mpr hw⟩⟩
  have hPx_sub_shift_Rk : ∀ σ ∈ I_x, ∀ z ∈ P_x, z - σ ∈ R_k := by
    intro σ hσ z hzP
    have hσSigma : σ ∈ SigmaN := (Finset.mem_filter.mp hσ).1
    obtain ⟨w, hw⟩ := (Finset.mem_filter.mp hσ).2
    rw [Finset.mem_inter, Finset.mem_image] at hw
    rcases hw with ⟨⟨f, hf, hwf⟩, hwP⟩
    have hfR := hF_sub_Rk f hf
    have hx_outer : x - σ ∈ outer := by
      rw [mem_rect] at hfR hwP ⊢
      have hw1 : σ.1 + f.1 = w.1 := congrArg Prod.fst hwf
      have hw2 : σ.2 + f.2 = w.2 := congrArg Prod.snd hwf
      have hk1 : ((k * n₁ : ℕ) : ℤ) ≤ (((k + 1) * n₁ : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_right n₁ (Nat.le_succ k))
      have hk2 : ((k * n₂ : ℕ) : ℤ) ≤ (((k + 1) * n₂ : ℕ) : ℤ) :=
        Int.ofNat_le.mpr (Nat.mul_le_mul_right n₂ (Nat.le_succ k))
      simp only [Prod.fst_sub, Prod.snd_sub]
      omega
    have hx_not_ring : x - σ ∉ R_ring := by
      intro hmem
      apply hxbad
      rw [Finset.mem_biUnion]
      refine ⟨σ, hσSigma, Finset.mem_image.mpr ⟨x - σ, hmem, ?_⟩⟩
      ext <;> simp
    have hx_inner : x - σ ∈ inner := by
      by_contra hnot_in
      exact hx_not_ring (Finset.mem_sdiff.mpr ⟨hx_outer, hnot_in⟩)
    rw [mem_rect] at hx_inner hzP ⊢
    simp only [Prod.fst_sub, Prod.snd_sub] at hx_inner ⊢
    have hkn1_eq : (((k - 1) * n₁ : ℕ) : ℤ) + (n₁ : ℤ) = ((k * n₁ : ℕ) : ℤ) := by
      have : (k - 1) * n₁ + n₁ = k * n₁ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      exact_mod_cast this
    have hkn2_eq : (((k - 1) * n₂ : ℕ) : ℤ) + (n₂ : ℤ) = ((k * n₂ : ℕ) : ℤ) := by
      have : (k - 1) * n₂ + n₂ = k * n₂ := by
        rw [← Nat.add_one_mul]; congr 1; omega
      exact_mod_cast this
    omega
  let B_x : Finset (ZMod n₁ × ZMod n₂) := I_x.image (modL n₁ n₂)
  apply hnot
  refine ⟨B_x, fun g => ?_⟩
  obtain ⟨z₁, hz₁_ge, hz₁_lt, hz₁_mod⟩ := exists_rep_in_Ico hn₁ x.1 g.1
  obtain ⟨z₂, hz₂_ge, hz₂_lt, hz₂_mod⟩ := exists_rep_in_Ico hn₂ x.2 g.2
  let z : ℤ × ℤ := (z₁, z₂)
  have hzP : z ∈ P_x := by
    rw [mem_rect]
    exact ⟨⟨hz₁_ge, hz₁_lt⟩, ⟨hz₂_ge, hz₂_lt⟩⟩
  have hz_mod : modL n₁ n₂ z = g := Prod.ext hz₁_mod hz₂_mod
  obtain ⟨⟨⟨f₀, hf₀⟩, ⟨σ₀, hσ₀⟩⟩, hsum₀, _⟩ := hS z
  have hσ₀_Ix : σ₀ ∈ I_x := by
    rw [hmem_Ix]
    refine ⟨hσ₀, ⟨z, Finset.mem_inter.mpr ⟨?_, hzP⟩⟩⟩
    refine Finset.mem_image.mpr ⟨f₀, hf₀, ?_⟩
    ext
    · have := congrArg Prod.fst hsum₀; simp only [Prod.fst_add] at *; omega
    · have := congrArg Prod.snd hsum₀; simp only [Prod.snd_add] at *; omega
  have ha₀ : modL n₁ n₂ f₀ ∈ A := ((mem_liftSet_iff hn₁ hn₂ A f₀).mp hf₀).2
  have hb₀ : modL n₁ n₂ σ₀ ∈ B_x := Finset.mem_image.mpr ⟨σ₀, hσ₀_Ix, rfl⟩
  have hab₀ : modL n₁ n₂ f₀ + modL n₁ n₂ σ₀ = g := by
    rw [← modL_add, ← hz_mod, show f₀ + σ₀ = z from hsum₀]
  refine ⟨(⟨modL n₁ n₂ f₀, ha₀⟩, ⟨modL n₁ n₂ σ₀, hb₀⟩), hab₀, ?_⟩
  rintro ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ hab
  rcases Finset.mem_image.mp hb with ⟨σ, hσ_Ix, rfl⟩
  have hσS : σ ∈ S := ((hmem_Ix σ).mp hσ_Ix).1
  have hf_Rk : z - σ ∈ R_k := hPx_sub_shift_Rk σ hσ_Ix z hzP
  have hf_mod : modL n₁ n₂ (z - σ) = a := by
    rw [modL_sub, hz_mod]
    have : a + modL n₁ n₂ σ = g := hab
    exact eq_sub_of_add_eq this |>.symm
  have hf_F : z - σ ∈ F := (mem_liftSet_iff hn₁ hn₂ A (z - σ)).mpr ⟨hf_Rk, hf_mod.symm ▸ ha⟩
  have hsum_z : ((z - σ).1 + σ.1, (z - σ).2 + σ.2) = z := by
    ext <;> simp
  have huniq := (hS z).unique
    (y₁ := (⟨z - σ, hf_F⟩, ⟨σ, hσS⟩))
    (y₂ := (⟨f₀, hf₀⟩, ⟨σ₀, hσ₀⟩))
    hsum_z hsum₀
  have hf_eq : z - σ = f₀ := congrArg (fun p => p.1.1) huniq
  have hσ_eq : σ = σ₀ := congrArg (fun p => p.2.1) huniq
  refine Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)
  · simp [← hf_mod, hf_eq]
  · simp [hσ_eq]

end FugledeDim2.Transfer


/- ## Final Assembly: Disproof of `FugledeConjectureFor 2` -/

namespace FugledeDim2

open FugledeDim2.Bridge
open FugledeDim2.Finite
open FugledeDim2.Transfer

/-- General assembly lemma parameterized by abstract `n₁ n₂ k N` so Lean never unfolds `Fin N`. -/
theorem not_fugledeConjectureFor_two_of_finite_group
    {n₁ n₂ k N : ℕ} (hn₁ : 0 < n₁) (hn₂ : 0 < n₂) (hk3 : 3 ≤ k)
    (A Λ : Finset (ZMod n₁ × ZMod n₂))
    (hA_ne : A.Nonempty)
    (hA_card : A.card * k ^ 2 = N)
    (hΛ_card : Λ.card * k ^ 2 = N)
    (hN : 0 < N)
    (hα : 8 * n₁ * n₂ < A.card * k)
    (h_orth_fin : ∀ u ∈ Λ, ∀ v ∈ Λ, u ≠ v →
      ∑ a ∈ A, Complex.exp (2 * Real.pi * Complex.I *
        ((((v.1.val : ℝ) - (u.1.val : ℝ)) / n₁) * (a.1.val : ℝ) +
         (((v.2.val : ℝ) - (u.2.val : ℝ)) / n₂) * (a.2.val : ℝ))) = 0)
    (h_not_tiles : ¬ ∃ B : Finset (ZMod n₁ × ZMod n₂),
      ∀ g : ZMod n₁ × ZMod n₂, ∃! p : {a // a ∈ A} × {b // b ∈ B}, p.1.1 + p.2.1 = g) :
    ¬ FugledeConjectureFor 2 := by
  have hk0 : 0 < k := by omega
  let Q : Finset (Fin k × Fin k) :=
    (Finset.univ : Finset (Fin k)) ×ˢ (Finset.univ : Finset (Fin k))
  have hQ_card : Q.card = k ^ 2 := by
    simp [Q, sq]
  let PA : Finset ((ZMod n₁ × ZMod n₂) × (Fin k × Fin k)) := A ×ˢ Q
  let PΛ : Finset ((ZMod n₁ × ZMod n₂) × (Fin k × Fin k)) := Λ ×ˢ Q
  have hPA_card : Fintype.card {p // p ∈ PA} = N := by
    rw [Fintype.card_coe, Finset.card_product, hQ_card, hA_card]
  have hPΛ_card : Fintype.card {p // p ∈ PΛ} = N := by
    rw [Fintype.card_coe, Finset.card_product, hQ_card, hΛ_card]
  let eA : Fin N ≃ {p // p ∈ PA} := (Fintype.equivFinOfCardEq hPA_card).symm
  let eΛ : Fin N ≃ {p // p ∈ PΛ} := (Fintype.equivFinOfCardEq hPΛ_card).symm
  let a : Fin N → ℤ × ℤ := fun idx => liftPoint n₁ n₂ (eA idx).1.1 (eA idx).1.2
  let b : Fin N → ℝ × ℝ := fun idx => liftFreq n₁ n₂ k (eΛ idx).1.1 (eΛ idx).1.2
  have ha_inj : Function.Injective a := by
    intro i j hij
    have hpair := liftPoint_injective (n₁ := n₁) (n₂ := n₂) (k := k) hn₁ hn₂ hij
    exact eA.injective (Subtype.ext hpair)
  have h_img : Finset.univ.image a = liftSet n₁ n₂ k A := by
    ext z
    simp only [Finset.mem_image, Finset.mem_univ, true_and, liftSet]
    constructor
    · rintro ⟨idx, rfl⟩
      exact ⟨(eA idx).1, (eA idx).2, rfl⟩
    · rintro ⟨p, hp, rfl⟩
      refine ⟨eA.symm ⟨p, hp⟩, ?_⟩
      simp [a]
  have hb_mod : ∀ i j : Fin N, i ≠ j →
      ¬ (∃ m : ℤ × ℤ, (b i).1 - (b j).1 = m.1 ∧ (b i).2 - (b j).2 = m.2) := by
    intro i j hij
    have hne : (eΛ i).1 ≠ (eΛ j).1 := fun h => hij (eΛ.injective (Subtype.ext h))
    exact liftFreq_mod_ne hn₁ hn₂ hk0 hne
  have h_orth : ∀ i j : Fin N, i ≠ j →
      ∑ idx : Fin N, Complex.exp (2 * Real.pi * Complex.I *
        (((b j).1 - (b i).1) * (a idx).1 + ((b j).2 - (b i).2) * (a idx).2)) = 0 := by
    intro i j hij
    have hne : (eΛ i).1 ≠ (eΛ j).1 := fun h => hij (eΛ.injective (Subtype.ext h))
    have hsum_eq :
        (∑ idx : Fin N, Complex.exp (2 * Real.pi * Complex.I *
          (((b j).1 - (b i).1) * (a idx).1 + ((b j).2 - (b i).2) * (a idx).2))) =
        ∑ x ∈ liftSet n₁ n₂ k A, Complex.exp (2 * Real.pi * Complex.I *
          (((b j).1 - (b i).1) * (x.1 : ℝ) + ((b j).2 - (b i).2) * (x.2 : ℝ))) := by
      rw [← h_img, Finset.sum_image (fun x _ y _ hxy => ha_inj hxy)]
      refine Finset.sum_congr rfl fun idx _ => ?_
      simp only [Complex.ofReal_intCast]
    rw [hsum_eq]
    have hiΛ : (eΛ i).1.1 ∈ Λ := (Finset.mem_product.mp (eΛ i).2).1
    have hjΛ : (eΛ j).1.1 ∈ Λ := (Finset.mem_product.mp (eΛ j).2).1
    exact liftFreq_orth hn₁ hn₂ hk0 h_orth_fin hiΛ hjΛ hne
  have h_not_tile : ¬ Bridge.DiscreteTiles (Finset.univ.image a) := by
    rw [h_img]
    exact not_discreteTiles_liftSet hn₁ hn₂ hk3 hA_ne hα h_not_tiles
  exact not_fugledeConjectureFor_two_of_discrete hN a ha_inj b hb_mod h_orth h_not_tile

/-- Disproof of 2-dimensional Fuglede's conjecture (`Fuglede.FugledeConjecture.variants.dim_2`):
the bounded measurable positive-measure set `Ω = squareUnion (liftSet 60 12 97 A_plus)` in `ℝ²`
is spectral (`isSpectral Ω`) yet does not tile `ℝ²` by translations (`¬ tilesByTranslation Ω`). -/
lemma fuglede_dim_2_disproof : ¬ FugledeConjectureFor 2 := by
  refine not_fugledeConjectureFor_two_of_finite_group
    (n₁ := 60) (n₂ := 12) (k := 97) (N := 60 * 97 ^ 2)
    (by decide) (by decide) (by decide) A_plus Λ_plus
    ?_ ?_ ?_ (by decide) ?_ Λ_plus_orth A_plus_not_tiles
  · rw [← Finset.card_pos, A_plus_card]; decide
  · rw [A_plus_card]
  · rw [Λ_plus_card]
  · rw [A_plus_card]; decide

end FugledeDim2


end

/--
**Fuglede's conjecture** in two dimensions: A bounded subset of ℝ^2 with positive Lebesgue measure is spectral iff it tiles ℝ^2 by translation.

[Zh26], a July 2026 preprint, announces a negative answer in both directions, from two
explicit $60$-point subsets of $\mathbb{Z}_{60} \times \mathbb{Z}_{12}$ lifted to finite
unions of unit squares in $\mathbb{R}^2$. It is not yet published.
-/
@[category research solved, question, AMS 42 46 47]
theorem FugledeConjecture.variants.dim_2 :
    ¬ FugledeConjectureFor 2 :=
  FugledeDim2.fuglede_dim_2_disproof

/--
**Fuglede's conjecture** fails in every dimension $n \geq 3$: for each such $n$ there is a bounded
subset of $\mathbb{R}^n$ with positive Lebesgue measure that is spectral but does not tile
$\mathbb{R}^n$ by translation, or that tiles $\mathbb{R}^n$ by translation but is not spectral.
(Note that counterexamples in lower dimensions would also disprove the conjecture in higher
dimensions.)
-/
@[category research solved, AMS 42 46 47]
theorem FugledeConjecture.variants.dim_3_or_higher (n : ℕ) (hn : 3 ≤ n) :
    ¬ FugledeConjectureFor n := by
  sorry

end Fuglede
