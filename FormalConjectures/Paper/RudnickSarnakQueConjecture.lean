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
# The Rudnick--Sarnak quantum unique ergodicity conjecture

Let $\Gamma \backslash \mathbb{H}^2$ be a compact hyperbolic surface. Quantum unique ergodicity
asserts that the $L^2$-masses of Laplace eigenfunctions become equidistributed as the eigenvalue
tends to infinity.

Quantum ergodicity gives the same conclusion along a density-one subsequence. Lindenstrauss proved
the conjecture for Hecke eigenforms on arithmetic surfaces. The conjecture remains open for a
general compact hyperbolic surface.

*References:*
- [RS94] Z. Rudnick and P. Sarnak,
  [*The behaviour of eigenstates of arithmetic hyperbolic manifolds*](https://doi.org/10.1007/BF02099418),
  Comm. Math. Phys. **161** (1994), 195–213.
- [Shn74] A. I. Shnirelman, *Ergodic properties of eigenfunctions*, Uspekhi Mat. Nauk **29**
  (1974), 181–182.
- [Col85] Y. Colin de Verdière, *Ergodicité et fonctions propres du laplacien*,
  Comm. Math. Phys. **102** (1985), 497–502.
- [Zel87] S. Zelditch, *Uniform distribution of eigenfunctions on compact hyperbolic surfaces*,
  Duke Math. J. **55** (1987), 919–941.
- [Lin06] E. Lindenstrauss, *Invariant measures and arithmetic quantum unique ergodicity*,
  Ann. of Math. **163** (2006), 165–219.

*AMS classification:* 11F72, 37D40, 58J51.
-/

@[expose] public section

open MeasureTheory Set Filter
open scoped MatrixGroups Topology

namespace RudnickSarnakQueConjecture

/-- The upper half-plane, written in coordinates $(x,y)$ with $y > 0$. -/
def upperHalfPlane : Set (ℝ × ℝ) :=
  {p | 0 < p.2}

/-- The Möbius action of $\mathrm{SL}(2,\mathbb{R})$ on the upper half-plane. -/
noncomputable def moebius (g : SL(2, ℝ)) (p : ℝ × ℝ) : ℝ × ℝ :=
  let z : ℂ := p.1 + p.2 * Complex.I
  let w := ((g 0 0 : ℂ) * z + g 0 1) / ((g 1 0 : ℂ) * z + g 1 1)
  (w.re, w.im)

/-- Hyperbolic area density $y^{-2}\,dx\,dy$ on the upper half-plane. -/
noncomputable def hypDensity (p : ℝ × ℝ) : ENNReal :=
  ENNReal.ofReal (1 / p.2 ^ 2)

/-- Hyperbolic area measure on the upper half-plane. -/
noncomputable def hypMeasure : Measure (ℝ × ℝ) :=
  (volume.restrict upperHalfPlane).withDensity hypDensity

/-- Hyperbolic area of a set. -/
noncomputable def hypArea (F : Set (ℝ × ℝ)) : ℝ :=
  (hypMeasure F).toReal

/-- Partial derivative in the $x$-coordinate. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun x => f (x, p.2)) p.1

/-- Partial derivative in the $y$-coordinate. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  deriv (fun y => f (p.1, y)) p.2

/-- The hyperbolic Laplacian $-y^2(\partial_x^2 + \partial_y^2)$. -/
noncomputable def hypLaplacian (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  -p.2 ^ 2 * (partialX (partialX f) p + partialY (partialY f) p)

/-- A cocompact torsion-free Fuchsian group, with a measurable fundamental domain whose closure is
compact inside the upper half-plane and whose $\Gamma$-translates tile the upper half-plane up to
null sets. -/
structure CocompactFuchsianGroup where
  /-- The lattice in $\mathrm{SL}(2,\mathbb{R})$. -/
  Γ : Subgroup SL(2, ℝ)
  /-- A fundamental domain in the upper half-plane. -/
  F : Set (ℝ × ℝ)
  measurable : MeasurableSet F
  subset_upper : F ⊆ upperHalfPlane
  closure_subset_upper : closure F ⊆ upperHalfPlane
  compact_closure : IsCompact (closure F)
  ae_covers : ∀ᵐ p ∂hypMeasure, ∃ γ ∈ Γ, p ∈ moebius γ '' F
  ae_disjoint : Pairwise fun γ₁ γ₂ : Γ =>
    AEDisjoint hypMeasure (moebius γ₁.1 '' F) (moebius γ₂.1 '' F)
  area_pos : 0 < hypArea F
  area_ne_top : hypMeasure F ≠ ⊤
  free :
    ∀ γ ∈ Γ, γ ≠ 1 → ∀ p ∈ upperHalfPlane, moebius γ p ≠ p
  properlyDiscontinuous :
    ∀ K : Set (ℝ × ℝ), IsCompact K → K ⊆ upperHalfPlane →
      {γ ∈ Γ | ((moebius γ) '' K ∩ K).Nonempty}.Finite

/-- A $\Gamma$-invariant, $L^2$-normalized eigenfunction of the hyperbolic Laplacian. -/
def IsNormalizedEigenfunction (G : CocompactFuchsianGroup) (φ : ℝ × ℝ → ℝ) (lam : ℝ) : Prop :=
  ContDiffOn ℝ ⊤ φ upperHalfPlane ∧
    (∀ γ ∈ G.Γ, ∀ p ∈ upperHalfPlane, φ (moebius γ p) = φ p) ∧
      (∀ p ∈ upperHalfPlane, hypLaplacian φ p = lam * φ p) ∧
        ∫ p in G.F, φ p ^ 2 ∂hypMeasure = 1

/-- The hyperbolic Laplacian annihilates constant functions. -/
@[category test, AMS 11 37 58]
theorem hypLaplacian_const (c : ℝ) (p : ℝ × ℝ) :
    hypLaplacian (fun _ => c) p = 0 := by
  simp [hypLaplacian, partialX, partialY, deriv_const']

/-- The hyperbolic Laplacian annihilates the coordinate function $y$. -/
@[category test, AMS 11 37 58]
theorem hypLaplacian_y (p : ℝ × ℝ) :
    hypLaplacian (fun q => q.2) p = 0 := by
  have hx : partialX (fun q : ℝ × ℝ => q.2) = fun _ => 0 := by
    funext q
    simp [partialX, deriv_const']
  have hy : partialY (fun q : ℝ × ℝ => q.2) = fun _ => 1 := by
    funext q
    simp [partialY, deriv_id'']
  have hxx : partialX (partialX fun q : ℝ × ℝ => q.2) p = 0 := by
    rw [hx]
    simp [partialX, deriv_const']
  have hyy : partialY (partialY fun q : ℝ × ℝ => q.2) p = 0 := by
    rw [hy]
    simp [partialY, deriv_const']
  simp [hypLaplacian, hxx, hyy]

/-- The hyperbolic Laplacian of $y^2$ is $-2y^2$. -/
@[category test, AMS 11 37 58]
theorem hypLaplacian_y_sq (p : ℝ × ℝ) :
    hypLaplacian (fun q => q.2 ^ 2) p = -2 * p.2 ^ 2 := by
  have hx : partialX (fun q : ℝ × ℝ => q.2 ^ 2) = fun _ => 0 := by
    funext q
    simp [partialX, deriv_const']
  have hy : partialY (fun q : ℝ × ℝ => q.2 ^ 2) = fun q => 2 * q.2 := by
    funext q
    simp [partialY]
  have hyy : partialY (partialY fun q : ℝ × ℝ => q.2 ^ 2) p = 2 := by
    rw [hy]
    simp [partialY, deriv_const_mul_id]
  have hxx : partialX (partialX fun q : ℝ × ℝ => q.2 ^ 2) p = 0 := by
    rw [hx]
    simp [partialX, deriv_const']
  simp [hypLaplacian, hxx, hyy]
  ring

/-- Hyperbolic area of the rectangle $[a,b]\times[c,d]$ with $0 < c \le d$. -/
@[category test, AMS 11 37 58]
theorem hypArea_rectangle {a b c d : ℝ} (hab : a ≤ b) (hc : 0 < c) (hcd : c ≤ d) :
    hypArea (Icc a b ×ˢ Icc c d) = (b - a) * (1 / c - 1 / d) := by
  have hsub : Icc a b ×ˢ Icc c d ⊆ upperHalfPlane := by
    intro p hp
    exact hc.trans_le hp.2.1
  have hmeas : MeasurableSet (Icc a b ×ˢ Icc c d) :=
    measurableSet_Icc.prod measurableSet_Icc
  have hdens : Measurable hypDensity := by
    unfold hypDensity
    fun_prop
  have hvol :
      hypMeasure (Icc a b ×ˢ Icc c d) =
        ∫⁻ p in Icc a b ×ˢ Icc c d, hypDensity p ∂volume := by
    rw [hypMeasure, withDensity_apply _ hmeas, Measure.restrict_restrict hmeas,
      inter_eq_left.2 hsub]
  have hprod :
      ∫⁻ p in Icc a b ×ˢ Icc c d, hypDensity p ∂volume =
        ∫⁻ x in Icc a b, ∫⁻ y in Icc c d, ENNReal.ofReal (1 / y ^ 2) ∂volume ∂volume := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict, lintegral_prod]
    · rfl
    · exact hdens.aemeasurable
  have hFTC :
      ∫ y in c..d, (1 / y ^ 2) = 1 / c - 1 / d := by
    have hderiv : ∀ y ∈ uIcc c d, HasDerivAt (fun t : ℝ => -1 / t) (1 / y ^ 2) y := by
      intro y hy
      have hy0 : y ≠ 0 := by
        have : c ≤ y := by
          rw [uIcc_of_le hcd] at hy
          exact hy.1
        exact (hc.trans_le this).ne'
      have h := (hasDerivAt_inv hy0).neg
      convert h using 1
      · ext t
        simp [div_eq_mul_inv]
      · field_simp [hy0]
    have hint : IntervalIntegrable (fun y : ℝ => 1 / y ^ 2) volume c d := by
      refine ContinuousOn.intervalIntegrable ?_
      refine ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_
      intro y hy
      have : c ≤ y := by
        rw [uIcc_of_le hcd] at hy
        exact hy.1
      exact pow_ne_zero 2 (hc.trans_le this).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    field_simp
    ring
  have hnn : 0 ≤ (b - a) * (1 / c - 1 / d) := by
    have : 0 ≤ 1 / c - 1 / d := by
      rw [sub_nonneg, one_div, one_div]
      exact inv_anti₀ hc hcd
    exact mul_nonneg (sub_nonneg.2 hab) this
  have hlint :
      ∫⁻ y in Icc c d, ENNReal.ofReal (1 / y ^ 2) ∂volume =
        ENNReal.ofReal (1 / c - 1 / d) := by
    have hpos : ∀ y ∈ Icc c d, 0 ≤ 1 / y ^ 2 := fun y hy => by positivity
    rw [← ofReal_integral_eq_lintegral_ofReal]
    · rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hcd, hFTC]
    · refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
      refine ContinuousOn.div continuousOn_const (continuousOn_pow 2) ?_
      intro y hy
      exact pow_ne_zero 2 (hc.trans_le hy.1).ne'
    · exact (ae_restrict_mem measurableSet_Icc).mono hpos
  rw [hypArea, hvol, hprod]
  simp_rw [hlint]
  rw [setLIntegral_const, Real.volume_Icc, ENNReal.toReal_mul, ENNReal.toReal_ofReal (sub_nonneg.2 hab),
    ENNReal.toReal_ofReal]
  · ring
  · rw [sub_nonneg, one_div, one_div]
    exact inv_anti₀ hc hcd

/--
The Rudnick--Sarnak quantum unique ergodicity conjecture ([RS94, §1]). On a compact hyperbolic
surface, the $L^2$-masses of a sequence of normalized eigenfunctions with eigenvalues tending to
infinity become equidistributed with respect to hyperbolic area against every continuous
$\Gamma$-invariant observable on the upper half-plane.
-/
@[category research open, AMS 11 37 58]
theorem rudnick_sarnak_que_conjecture :
    ∀ G : CocompactFuchsianGroup,
      ∀ (φ : ℕ → ℝ × ℝ → ℝ) (lam : ℕ → ℝ),
        (∀ n, IsNormalizedEigenfunction G (φ n) (lam n)) →
          Tendsto lam atTop atTop →
            ∀ a : ℝ × ℝ → ℝ, ContinuousOn a upperHalfPlane →
              (∀ γ ∈ G.Γ, ∀ p ∈ upperHalfPlane, a (moebius γ p) = a p) →
                (∃ M : ℝ, ∀ p ∈ upperHalfPlane, |a p| ≤ M) →
                  Tendsto (fun n => ∫ p in G.F, a p * φ n p ^ 2 ∂hypMeasure) atTop
                    (𝓝 ((1 / hypArea G.F) * ∫ p in G.F, a p ∂hypMeasure)) := by
  sorry

end RudnickSarnakQueConjecture
