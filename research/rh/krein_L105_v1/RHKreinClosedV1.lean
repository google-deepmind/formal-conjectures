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

import RHKreinCertificateV1

/-!
# Krein pairings on a closed support interval

The column integral is continuous in its displacement. Its vanishing outside the
difference interval therefore extends to the two touching endpoints. For ordinary
hats we use that the nonzero set of a continuous function is open.
-/

open MeasureTheory FourierTransform
open scoped ContDiff
set_option autoImplicit false
noncomputable section

namespace AEGIS.RHKreinClosedV1
open RHKreinCertificateV1

theorem padded {G : ℝ → ℂ} {a b : ℝ} (hs : tsupport G ⊆ Set.Icc a b)
    {e : ℝ} (he : 0 < e) : tsupport G ⊆ Set.Ioo (a - e) (b + e) :=
  hs.trans fun _ hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩

/-- At distance exactly the width, every boundary column still pairs to zero. -/
theorem column_closed (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (a b : ℝ)
    (hs : tsupport G ⊆ Set.Icc a b) (j : ℕ) (L : ℝ) (hL : b - a ≤ L) :
    ∫ ξ : ℝ, ((Complex.normSq (𝓕 G ξ) : ℝ) : ℂ) *
        ((2 * Real.pi * Complex.I * ξ) ^ j * Complex.exp (↑(2 * Real.pi * ξ * L) * Complex.I)) = 0 := by
  let f : ℝ → ℂ := fun ξ => (Complex.normSq (𝓕 G ξ) : ℂ) * (2 * Real.pi * Complex.I * ξ) ^ j
  have hi : Integrable f := by
    simpa [f] using column_integrable G hG _ _ (padded hs zero_lt_one) j 0
  have hc : Continuous (𝓕 f) :=
    VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
      (innerSL ℝ).continuous₂ hi
  have hid (x : ℝ) : 𝓕 f (-x) = ∫ ξ : ℝ, (Complex.normSq (𝓕 G ξ) : ℂ) *
      ((2 * Real.pi * Complex.I * ξ) ^ j * Complex.exp (↑(2 * Real.pi * ξ * x) * Complex.I)) := by
    rw [Real.fourier_real_eq_integral_exp_smul]
    congr 1
    funext ξ
    rw [smul_eq_mul]
    unfold f
    push_cast
    ring_nf
  have hz : Set.Ioi (b - a) ⊆ {x : ℝ | 𝓕 f (-x) = 0} := by
    intro x hx
    change b - a < x at hx
    have he : 0 < (x - (b - a)) / 2 := by linarith
    exact (hid x).trans (column_zero G hG _ _ (padded hs he) j x (by linarith))
  have hcl := closure_minimal hz (isClosed_eq (hc.comp continuous_neg) continuous_const)
  rw [closure_Ioi] at hcl
  rw [← hid]
  exact hcl hL

/-- Only the open interval can contain nonzero values, even when the topological
support meets one or both ends. -/
theorem nonzero_inside (G : ℝ → ℂ) (hc : Continuous G) {a b : ℝ}
    (hs : tsupport G ⊆ Set.Icc a b) : ∀ y, G y ≠ 0 → y ∈ Set.Ioo a b := by
  rw [← interior_Icc]
  have ho : IsOpen (Function.support G) := isOpen_ne_fun hc continuous_const
  exact fun _ hy => interior_maximal ((subset_tsupport G).trans hs) ho hy

/-- Exact removal of the finite corrections from a weighted Fourier integral.
The two integral calculations follow `RHKreinCertificateV1.certificate_lower_bound`. -/
theorem erase_corrections (G : ℝ → ℂ) (hG : ContDiff ℝ ∞ G) (a b : ℝ)
    (hs : tsupport G ⊆ Set.Icc a b) (L : ℝ) (hL : b - a ≤ L) (F S : ℝ → ℝ)
    {n : ℕ} (H : Fin n → ℝ → ℂ) (hHc : ∀ i, Continuous (H i)) (hHi : ∀ i, Integrable (H i))
    (hFH : ∀ i, Integrable (𝓕 (H i))) (hHs : ∀ i u, |u| < b - a → H i u = 0)
    {k : ℕ} (d : Fin k → ℂ) (j : Fin k → ℕ)
    (hi : Integrable fun ξ => S ξ * Complex.normSq (𝓕 G ξ))
    (he : ∀ ξ : ℝ, F ξ = S ξ + (∑ i, 𝓕 (H i) ξ).re +
      ∑ l, 2 * (d l * ((2 * Real.pi * Complex.I * ξ) ^ j l *
        Complex.exp (↑(2 * Real.pi * ξ * L) * Complex.I))).re) :
    (∫ ξ, F ξ * Complex.normSq (𝓕 G ξ)) = ∫ ξ, S ξ * Complex.normSq (𝓕 G ξ) := by
  have hts := padded hs zero_lt_one
  set P : ℝ → ℝ := fun ξ => Complex.normSq (𝓕 G ξ) with hP
  set col : Fin k → ℝ → ℂ := fun l ξ =>
    (P ξ : ℂ) * ((2 * Real.pi * Complex.I * ξ) ^ j l *
      Complex.exp (↑(2 * Real.pi * ξ * L) * Complex.I)) with hcol
  set hat : Fin n → ℝ → ℂ := fun i ξ => (P ξ : ℂ) * 𝓕 (H i) ξ with hhat
  have hcolI : ∀ l, Integrable (col l) := fun l => column_integrable G hG _ _ hts (j l) L
  have hcol0 : ∀ l, ∫ ξ, col l ξ = 0 := fun l => column_closed G hG a b hs (j l) L hL
  have hhatI : ∀ i, Integrable (hat i) := fun i => hat_integrable G hG _ _ hts (H i) (hFH i)
  have hhat0 : ∀ i, ∫ ξ, hat i ξ = 0 := fun i =>
    AEGIS.RHKreinPairingV13.krein_pairing G a b (integrable_G G hG _ _ hts)
      (nonzero_inside G hG.continuous hs) (H i) (hHc i) (hHi i) (hFH i) (hHs i)
  -- the extra terms, as a real integrand
  set E : ℝ → ℝ := fun ξ => (∑ i, hat i ξ).re + ∑ l, 2 * (d l * col l ξ).re with hE
  have hEI : Integrable E := by
    refine (integrable_finsetSum _ fun i _ => hhatI i).re.add ?_
    exact integrable_finsetSum _ fun l _ => (((hcolI l).const_mul (d l)).re.const_mul 2)
  have hE0 : ∫ ξ, E ξ = 0 := by
    change ∫ ξ, ((∑ i, hat i ξ).re + ∑ l, 2 * (d l * col l ξ).re) = 0
    have hA : Integrable (fun ξ => (∑ i, hat i ξ).re) :=
      (integrable_finsetSum _ fun i _ => hhatI i).re
    have hB : Integrable (fun ξ => ∑ l, 2 * (d l * col l ξ).re) :=
      integrable_finsetSum _ fun l _ => (((hcolI l).const_mul (d l)).re.const_mul 2)
    rw [integral_add hA hB]
    have h1 : ∫ ξ, (∑ i, hat i ξ).re = 0 := by
      rw [show (fun ξ => (∑ i, hat i ξ).re) = fun ξ => RCLike.re (∑ i, hat i ξ) from rfl,
        integral_re (integrable_finsetSum _ fun i _ => hhatI i), integral_finsetSum _
          fun i _ => hhatI i]
      simp [hhat0]
    have h2 : ∫ ξ, ∑ l, 2 * (d l * col l ξ).re = 0 := by
      have hT : ∀ l ∈ (Finset.univ : Finset (Fin k)),
          Integrable (fun ξ => 2 * (d l * col l ξ).re) :=
        fun l _ => (((hcolI l).const_mul (d l)).re.const_mul 2)
      rw [integral_finsetSum _ hT]
      refine Finset.sum_eq_zero fun l _ => ?_
      have hre : ∫ ξ, (d l * col l ξ).re = 0 := by
        have := integral_re ((hcolI l).const_mul (d l))
        simp only [RCLike.re_to_complex] at this
        rw [this, integral_const_mul, hcol0 l]; simp
      rw [integral_const_mul, hre, mul_zero]
    rw [h1, h2, add_zero]
  have hpt : (fun ξ => F ξ * P ξ) = fun ξ => S ξ * P ξ + E ξ := by
    funext ξ
    have hsum1 : (∑ i, hat i ξ).re = P ξ * (∑ i, 𝓕 (H i) ξ).re := by
      simp only [hhat, ← Finset.mul_sum, Complex.re_ofReal_mul]
    have hsum2 : ∑ l, 2 * (d l * col l ξ).re = P ξ * ∑ l, 2 * (d l * ((2 * Real.pi * Complex.I * ξ) ^ j l *
        Complex.exp (↑(2 * Real.pi * ξ * L) * Complex.I))).re := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun l _ => ?_
      simp only [hcol, mul_left_comm (d l) (P ξ : ℂ), Complex.re_ofReal_mul]
      ring
    rw [he]
    simp only [hE, hsum1, hsum2]
    ring
  change (∫ ξ, F ξ * P ξ) = ∫ ξ, S ξ * P ξ
  rw [hpt, integral_add hi hEI, hE0, add_zero]

#print axioms column_closed
#print axioms nonzero_inside
#print axioms erase_corrections
end AEGIS.RHKreinClosedV1
