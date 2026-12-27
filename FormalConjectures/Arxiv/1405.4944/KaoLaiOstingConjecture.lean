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
# The Kao–Lai–Osting conjecture

Let $0=\lambda_0<\lambda_1\le\lambda_2\le\cdots$ be the eigenvalues of the nonnegative
Laplace–Beltrami operator on a closed Riemannian surface. For the two-dimensional torus, Kao, Lai
and Osting conjectured that
$$\sup_g\lambda_k(\mathbb{T}^2,g)\,\operatorname{Area}(\mathbb{T}^2,g)
=\frac{8\pi^2}{\sqrt{3}}+8\pi(k-1)$$
for every integer $k\ge 1$, where the supremum runs over smooth Riemannian metrics. The lower bound
is approached by metrics degenerating to an equilateral flat torus together with $k-1$ round
spheres.

The case $k=1$ is a theorem of Nadirashvili. A November 2026 preprint of Pigazzini claims the case
$k=2$. The cases $k\ge 3$ remain open.

The two-torus is represented as $\mathbb{R}^2/\mathbb{Z}^2$. A smooth metric is a smooth
$\mathbb{Z}^2$-periodic positive definite matrix of coefficients. The Laplace–Beltrami operator is
the coordinate divergence formula, and $\lambda_k$ is defined by the Courant–Fischer min-max
principle for the associated Rayleigh quotient.

*References:*
- [KLO17] C.-Y. Kao, R. Lai and B. Osting, *Maximization of Laplace–Beltrami eigenvalues on closed
  Riemannian surfaces*, ESAIM Control Optim. Calc. Var. **23** (2017), 685–720. arXiv:1405.4944.
- [Na96] N. Nadirashvili, *Berger's isoperimetric problem and minimal immersions of surfaces*,
  Geom. Funct. Anal. **6** (1996), 877–897.
- [Pi26] A. Pigazzini, *The Kao–Lai–Osting conjecture for the second Laplace eigenvalue on
  Riemannian two-tori*, 2026. arXiv:2611.31024.
- [CE03] B. Colbois and A. El Soufi, *Extremal eigenvalues of the Laplacian in a conformal class of
  metrics: the conformal spectrum*, Ann. Global Anal. Geom. **24** (2003), 337–349.
-/

@[expose] public section

open MeasureTheory Set
open scoped Real ENNReal

namespace KaoLaiOstingConjecture

/-- A function on the plane is $\mathbb{Z}^2$-periodic. -/
def IsZ2Periodic (f : ℝ × ℝ → ℝ) : Prop :=
  ∀ x y : ℝ, ∀ m n : ℤ, f (x + m, y + n) = f (x, y)

/-- A smooth function on the two-torus, written in standard coordinates. -/
def IsSmoothPeriodic (f : ℝ × ℝ → ℝ) : Prop :=
  ContDiff ℝ ⊤ f ∧ IsZ2Periodic f

/-- A smooth Riemannian metric on $\mathbb{T}^2=\mathbb{R}^2/\mathbb{Z}^2$, given by its
coefficient functions in the standard coordinates. Positive-definiteness is the pair of conditions
$g_{11}>0$ and $\det g>0$. -/
structure SmoothMetricT2 where
  g11 : ℝ × ℝ → ℝ
  g12 : ℝ × ℝ → ℝ
  g22 : ℝ × ℝ → ℝ
  smooth11 : ContDiff ℝ ⊤ g11
  smooth12 : ContDiff ℝ ⊤ g12
  smooth22 : ContDiff ℝ ⊤ g22
  periodic11 : IsZ2Periodic g11
  periodic12 : IsZ2Periodic g12
  periodic22 : IsZ2Periodic g22
  pos11 : ∀ p, 0 < g11 p
  det_pos : ∀ p, 0 < g11 p * g22 p - g12 p ^ 2

/-- The determinant of the metric tensor. -/
def metricDet (g : SmoothMetricT2) (p : ℝ × ℝ) : ℝ :=
  g.g11 p * g.g22 p - g.g12 p ^ 2

/-- The Riemannian volume density $\sqrt{\det g}$. -/
noncomputable def sqrtDet (g : SmoothMetricT2) (p : ℝ × ℝ) : ℝ :=
  Real.sqrt (metricDet g p)

/-- The fundamental square $[0,1]\times[0,1]$. -/
def fundamentalSquare : Set (ℝ × ℝ) :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

/-- The area of $(\mathbb{T}^2,g)$. -/
noncomputable def area (g : SmoothMetricT2) : ℝ :=
  ∫ p in fundamentalSquare, sqrtDet g p

/-- The flat unit metric $dx^2+dy^2$. -/
def flatMetric : SmoothMetricT2 where
  g11 := fun _ => 1
  g12 := fun _ => 0
  g22 := fun _ => 1
  smooth11 := contDiff_const
  smooth12 := contDiff_const
  smooth22 := contDiff_const
  periodic11 := fun _ _ _ _ => rfl
  periodic12 := fun _ _ _ _ => rfl
  periodic22 := fun _ _ _ _ => rfl
  pos11 := fun _ => zero_lt_one
  det_pos := fun _ => by norm_num

/-- Partial derivative in the first coordinate. -/
noncomputable def partialX (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (1, 0)

/-- Partial derivative in the second coordinate. -/
noncomputable def partialY (f : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  fderiv ℝ f p (0, 1)

/-- The inverse metric coefficient $g^{11}$. -/
noncomputable def inv11 (g : SmoothMetricT2) (p : ℝ × ℝ) : ℝ :=
  g.g22 p / metricDet g p

/-- The inverse metric coefficient $g^{12}$. -/
noncomputable def inv12 (g : SmoothMetricT2) (p : ℝ × ℝ) : ℝ :=
  -g.g12 p / metricDet g p

/-- The inverse metric coefficient $g^{22}$. -/
noncomputable def inv22 (g : SmoothMetricT2) (p : ℝ × ℝ) : ℝ :=
  g.g11 p / metricDet g p

/-- The first flux coefficient $\sqrt{\det g}\,(g^{11}\partial_x f+g^{12}\partial_y f)$. -/
noncomputable def fluxX (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  sqrtDet g q * (inv11 g q * partialX f q + inv12 g q * partialY f q)

/-- The second flux coefficient $\sqrt{\det g}\,(g^{12}\partial_x f+g^{22}\partial_y f)$. -/
noncomputable def fluxY (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) (q : ℝ × ℝ) : ℝ :=
  sqrtDet g q * (inv12 g q * partialX f q + inv22 g q * partialY f q)

/-- The nonnegative Laplace–Beltrami operator
$\Delta_g f=-(\sqrt{\det g})^{-1}(\partial_x(\mathrm{flux}_x)+\partial_y(\mathrm{flux}_y))$. -/
noncomputable def laplaceBeltrami (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) : ℝ × ℝ → ℝ :=
  fun p => -(partialX (fluxX g f) p + partialY (fluxY g f) p) / sqrtDet g p

/-- The Dirichlet energy $\int_{\mathbb{T}^2}|\nabla f|_g^2\,d\mathrm{vol}_g$. -/
noncomputable def dirichletEnergy (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in fundamentalSquare,
    (inv11 g p * partialX f p ^ 2 + 2 * inv12 g p * partialX f p * partialY f p +
      inv22 g p * partialY f p ^ 2) * sqrtDet g p

/-- The squared $L^2$ norm $\int_{\mathbb{T}^2} f^2\,d\mathrm{vol}_g$. -/
noncomputable def l2NormSq (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) : ℝ :=
  ∫ p in fundamentalSquare, f p ^ 2 * sqrtDet g p

/-- The Rayleigh quotient of the Laplace–Beltrami operator. -/
noncomputable def rayleigh (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) : ℝ :=
  dirichletEnergy g f / l2NormSq g f

/-- A linear subspace of smooth periodic functions, recorded as a set. -/
def IsTestSubspace (V : Set (ℝ × ℝ → ℝ)) : Prop :=
  (∀ f ∈ V, IsSmoothPeriodic f) ∧
    (0 : ℝ × ℝ → ℝ) ∈ V ∧
      (∀ f ∈ V, ∀ c : ℝ, (fun p => c * f p) ∈ V) ∧
        ∀ f ∈ V, ∀ h ∈ V, (fun p => f p + h p) ∈ V

/-- Linear independence of a finite family of real functions. -/
def AreLinearlyIndependent {n : ℕ} (f : Fin n → (ℝ × ℝ → ℝ)) : Prop :=
  ∀ c : Fin n → ℝ, (fun p => ∑ i, c i * f i p) = 0 → ∀ i, c i = 0

/-- The set `V` contains at least `n` linearly independent functions. -/
def HasDimAtLeast (n : ℕ) (V : Set (ℝ × ℝ → ℝ)) : Prop :=
  ∃ f : Fin n → (ℝ × ℝ → ℝ), (∀ i, f i ∈ V) ∧ AreLinearlyIndependent f

/-- The supremum of the Rayleigh quotient on the nonzero elements of `V`. -/
noncomputable def rayleighSup (g : SmoothMetricT2) (V : Set (ℝ × ℝ → ℝ)) : ℝ :=
  sSup {r | ∃ f ∈ V, l2NormSq g f ≠ 0 ∧ r = rayleigh g f}

/-- The set V is spanned by n linearly independent functions, i.e. it is n-dimensional. -/
def HasDimExactly (n : ℕ) (V : Set (ℝ × ℝ → ℝ)) : Prop :=
  ∃ f : Fin n → (ℝ × ℝ → ℝ), (∀ i, f i ∈ V) ∧ AreLinearlyIndependent f ∧
    ∀ g ∈ V, ∃ c : Fin n → ℝ, g = fun p => ∑ i, c i * f i p

/-- The eigenvalue $\lambda_k$, counted with multiplicity, via the Courant–Fischer min-max
principle: the infimum of the Rayleigh supremum over $(k+1)$-dimensional test subspaces.
Restricting to finite-dimensional subspaces keeps the Rayleigh quotient bounded above on each
subspace, so the Rayleigh supremum does not collapse to the junk value $0$. -/
noncomputable def eigenvalue (g : SmoothMetricT2) (k : ℕ) : ℝ :=
  sInf {r | ∃ V, IsTestSubspace V ∧ HasDimExactly (k + 1) V ∧ r = rayleighSup g V}

/-- The conjectured value $8\pi^2/\sqrt{3}+8\pi(k-1)$. -/
noncomputable def kaoLaiOstingBound (k : ℕ) : ℝ :=
  8 * π ^ 2 / Real.sqrt 3 + 8 * π * ((k : ℝ) - 1)

/-- The supremum of $\lambda_k(\mathbb{T}^2,g)\,\operatorname{Area}(\mathbb{T}^2,g)$ over smooth
Riemannian metrics, valued in $\mathbb{R}_{\ge 0} \cup \{\infty\}$ so that an unbounded set of
values gives $\infty$ rather than the junk value $0$ of the real supremum. -/
noncomputable def normalizedEigenvalueSup (k : ℕ) : ℝ≥0∞ :=
  sSup {r : ℝ≥0∞ | ∃ g : SmoothMetricT2, r = ENNReal.ofReal (eigenvalue g k * area g)}

/-- The constant functions on the torus. -/
def constantFunctions : Set (ℝ × ℝ → ℝ) :=
  {f | ∃ c : ℝ, f = fun _ => c}

@[category API, AMS 35 58]
lemma metricDet_pos (g : SmoothMetricT2) (p : ℝ × ℝ) : 0 < metricDet g p :=
  g.det_pos p

@[category API, AMS 35 58]
lemma sqrtDet_pos (g : SmoothMetricT2) (p : ℝ × ℝ) : 0 < sqrtDet g p :=
  Real.sqrt_pos.2 (metricDet_pos g p)

@[category API, AMS 35 58]
lemma sqrtDet_ne_zero (g : SmoothMetricT2) (p : ℝ × ℝ) : sqrtDet g p ≠ 0 :=
  (sqrtDet_pos g p).ne'

@[category API, AMS 35 58]
lemma continuous_sqrtDet (g : SmoothMetricT2) : Continuous (sqrtDet g) := by
  unfold sqrtDet metricDet
  exact Real.continuous_sqrt.comp
    (((g.smooth11.continuous.mul g.smooth22.continuous).sub (g.smooth12.continuous.pow 2)))

@[category API, AMS 35 58]
lemma isCompact_fundamentalSquare : IsCompact fundamentalSquare :=
  isCompact_Icc.prod isCompact_Icc

@[category API, AMS 35 58]
lemma measurableSet_fundamentalSquare : MeasurableSet fundamentalSquare :=
  measurableSet_Icc.prod measurableSet_Icc

@[category API, AMS 35 58]
lemma volume_fundamentalSquare : volume fundamentalSquare = 1 := by
  rw [fundamentalSquare, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  simp

@[category API, AMS 35 58]
lemma integrableOn_sqrtDet (g : SmoothMetricT2) :
    IntegrableOn (sqrtDet g) fundamentalSquare :=
  (continuous_sqrtDet g).continuousOn.integrableOn_compact isCompact_fundamentalSquare

@[category API, AMS 35 58]
lemma area_pos (g : SmoothMetricT2) : 0 < area g := by
  have hnonneg : 0 ≤ᵐ[volume.restrict fundamentalSquare] sqrtDet g :=
    ae_of_all _ fun p => (sqrtDet_pos g p).le
  have hsupp : 0 < volume (Function.support (sqrtDet g) ∩ fundamentalSquare) := by
    have hsub : fundamentalSquare ⊆ Function.support (sqrtDet g) ∩ fundamentalSquare := by
      intro p hp
      exact ⟨(sqrtDet_pos g p).ne', hp⟩
    have hvol : volume fundamentalSquare = 1 := volume_fundamentalSquare
    have : (0 : ENNReal) < volume fundamentalSquare := by simp [hvol]
    exact this.trans_le (measure_mono hsub)
  exact (setIntegral_pos_iff_support_of_nonneg_ae hnonneg (integrableOn_sqrtDet g)).2 hsupp

@[category API, AMS 35 58]
lemma partialX_const (c : ℝ) (p : ℝ × ℝ) : partialX (fun _ => c) p = 0 := by
  simp [partialX, fderiv_const_apply]

@[category API, AMS 35 58]
lemma partialY_const (c : ℝ) (p : ℝ × ℝ) : partialY (fun _ => c) p = 0 := by
  simp [partialY, fderiv_const_apply]

@[category API, AMS 35 58]
lemma inverse_quadratic_nonneg (g : SmoothMetricT2) (p : ℝ × ℝ) (a b : ℝ) :
    0 ≤ inv11 g p * a ^ 2 + 2 * inv12 g p * a * b + inv22 g p * b ^ 2 := by
  have hdet : 0 < metricDet g p := metricDet_pos g p
  have hg11 : 0 < g.g11 p := g.pos11 p
  have hrewrite :
      inv11 g p * a ^ 2 + 2 * inv12 g p * a * b + inv22 g p * b ^ 2 =
        (g.g22 p * a ^ 2 - 2 * g.g12 p * a * b + g.g11 p * b ^ 2) / metricDet g p := by
    unfold inv11 inv12 inv22
    field_simp [hdet.ne']
    ring
  have hquad : 0 ≤ g.g22 p * a ^ 2 - 2 * g.g12 p * a * b + g.g11 p * b ^ 2 := by
    have hsq :
        g.g11 p * (b - g.g12 p / g.g11 p * a) ^ 2 + metricDet g p / g.g11 p * a ^ 2 =
          g.g22 p * a ^ 2 - 2 * g.g12 p * a * b + g.g11 p * b ^ 2 := by
      unfold metricDet
      field_simp [hg11.ne']
      ring
    rw [← hsq]
    have h1 : 0 ≤ g.g11 p * (b - g.g12 p / g.g11 p * a) ^ 2 :=
      mul_nonneg hg11.le (sq_nonneg _)
    have h2 : 0 ≤ metricDet g p / g.g11 p * a ^ 2 :=
      mul_nonneg (div_nonneg hdet.le hg11.le) (sq_nonneg _)
    exact add_nonneg h1 h2
  rw [hrewrite]
  exact div_nonneg hquad hdet.le

@[category API, AMS 35 58]
lemma continuous_partialX {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : Continuous (partialX f) := by
  unfold partialX
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

@[category API, AMS 35 58]
lemma continuous_partialY {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ⊤ f) : Continuous (partialY f) := by
  unfold partialY
  exact (hf.continuous_fderiv (by simp)).clm_apply continuous_const

@[category API, AMS 35 58]
lemma continuous_inv11 (g : SmoothMetricT2) : Continuous (inv11 g) := by
  unfold inv11 metricDet
  exact g.smooth22.continuous.div
    ((g.smooth11.continuous.mul g.smooth22.continuous).sub (g.smooth12.continuous.pow 2))
    fun p => (g.det_pos p).ne'

@[category API, AMS 35 58]
lemma continuous_inv12 (g : SmoothMetricT2) : Continuous (inv12 g) := by
  unfold inv12 metricDet
  exact g.smooth12.continuous.neg.div
    ((g.smooth11.continuous.mul g.smooth22.continuous).sub (g.smooth12.continuous.pow 2))
    fun p => (g.det_pos p).ne'

@[category API, AMS 35 58]
lemma continuous_inv22 (g : SmoothMetricT2) : Continuous (inv22 g) := by
  unfold inv22 metricDet
  exact g.smooth11.continuous.div
    ((g.smooth11.continuous.mul g.smooth22.continuous).sub (g.smooth12.continuous.pow 2))
    fun p => (g.det_pos p).ne'

@[category API, AMS 35 58]
lemma dirichletEnergy_nonneg (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) :
    0 ≤ dirichletEnergy g f := by
  refine setIntegral_nonneg measurableSet_fundamentalSquare ?_
  intro p _
  exact mul_nonneg (inverse_quadratic_nonneg g p _ _) (sqrtDet_pos g p).le

@[category API, AMS 35 58]
lemma l2NormSq_nonneg (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) : 0 ≤ l2NormSq g f := by
  refine setIntegral_nonneg measurableSet_fundamentalSquare ?_
  intro p _
  exact mul_nonneg (sq_nonneg _) (sqrtDet_pos g p).le

@[category API, AMS 35 58]
lemma rayleigh_nonneg (g : SmoothMetricT2) (f : ℝ × ℝ → ℝ) :
    0 ≤ rayleigh g f :=
  div_nonneg (dirichletEnergy_nonneg g f) (l2NormSq_nonneg g f)

@[category API, AMS 35 58]
lemma isZ2Periodic_fract {f : ℝ × ℝ → ℝ} (hf : IsZ2Periodic f) (p : ℝ × ℝ) :
    f (Int.fract p.1, Int.fract p.2) = f p := by
  have h := hf (Int.fract p.1) (Int.fract p.2) ⌊p.1⌋ ⌊p.2⌋
  have hx : Int.fract p.1 + (⌊p.1⌋ : ℝ) = p.1 := Int.fract_add_floor p.1
  have hy : Int.fract p.2 + (⌊p.2⌋ : ℝ) = p.2 := Int.fract_add_floor p.2
  simpa [hx, hy] using h.symm

@[category API, AMS 35 58]
lemma l2NormSq_pos_of_ne_zero (g : SmoothMetricT2) {f : ℝ × ℝ → ℝ}
    (hf : IsSmoothPeriodic f) (hne : f ≠ 0) : 0 < l2NormSq g f := by
  obtain ⟨p, hp⟩ : ∃ p, f p ≠ 0 := by
    by_contra h
    push Not at h
    exact hne (funext h)
  let q : ℝ × ℝ := (Int.fract p.1, Int.fract p.2)
  have hqf : f q ≠ 0 := by
    simpa [q, isZ2Periodic_fract hf.2 p] using hp
  let dens : ℝ × ℝ → ℝ := fun r => f r ^ 2 * sqrtDet g r
  have hdens_cont : Continuous dens :=
    (hf.1.continuous.pow 2).mul (continuous_sqrtDet g)
  have hdens_pos : 0 < dens q :=
    mul_pos (sq_pos_of_ne_zero hqf) (sqrtDet_pos g q)
  obtain ⟨ε, hε, hball⟩ :=
    Metric.continuous_iff.1 hdens_cont q (dens q / 2) (half_pos hdens_pos)
  let δ : ℝ := min (ε / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hδε : δ < ε := (min_le_left _ _).trans_lt (by linarith)
  have hδ1 : δ ≤ 1 / 4 := min_le_right _ _
  let r : ℝ × ℝ :=
    (if q.1 < δ then q.1 + δ else q.1, if q.2 < δ then q.2 + δ else q.2)
  have hrIoo : r ∈ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1 := by
    constructor
    · dsimp [r]
      split_ifs with h1
      · constructor <;> linarith [Int.fract_nonneg p.1, hδ, hδ1]
      · exact ⟨lt_of_lt_of_le hδ (le_of_not_gt h1), Int.fract_lt_one p.1⟩
    · dsimp [r]
      split_ifs with h2
      · constructor <;> linarith [Int.fract_nonneg p.2, hδ, hδ1]
      · exact ⟨lt_of_lt_of_le hδ (le_of_not_gt h2), Int.fract_lt_one p.2⟩
  have hrdist : dist r q < ε := by
    rw [Prod.dist_eq]
    refine max_lt ?_ ?_
    · dsimp [r]
      split_ifs with h1
      · simpa [Real.dist_eq, abs_of_pos hδ] using hδε
      · simpa using hε
    · dsimp [r]
      split_ifs with h2
      · simpa [Real.dist_eq, abs_of_pos hδ] using hδε
      · simpa using hε
  let U : Set (ℝ × ℝ) := Metric.ball q ε ∩ Ioo (0 : ℝ) 1 ×ˢ Ioo (0 : ℝ) 1
  have hUopen : IsOpen U :=
    Metric.isOpen_ball.inter (isOpen_Ioo.prod isOpen_Ioo)
  have hUne : U.Nonempty := ⟨r, hrdist, hrIoo⟩
  have hUvol : 0 < volume U :=
    hUopen.measure_pos volume hUne
  have hUsub : U ⊆ Function.support dens ∩ fundamentalSquare := by
    intro s hs
    have hsdens : dens q / 2 < dens s := by
      have := hball s hs.1
      have : |dens s - dens q| < dens q / 2 := by
        simpa [Real.dist_eq] using this
      linarith [abs_lt.mp this]
    have hsSq : s ∈ fundamentalSquare :=
      ⟨⟨hs.2.1.1.le, hs.2.1.2.le⟩, ⟨hs.2.2.1.le, hs.2.2.2.le⟩⟩
    exact ⟨((half_pos hdens_pos).trans hsdens).ne', hsSq⟩
  have hnonneg : 0 ≤ᵐ[volume.restrict fundamentalSquare] dens :=
    ae_of_all _ fun s => mul_nonneg (sq_nonneg _) (sqrtDet_pos g s).le
  have hint : IntegrableOn dens fundamentalSquare :=
    hdens_cont.continuousOn.integrableOn_compact isCompact_fundamentalSquare
  have hsupp : 0 < volume (Function.support dens ∩ fundamentalSquare) :=
    hUvol.trans_le (measure_mono hUsub)
  simpa [l2NormSq, dens] using
    (setIntegral_pos_iff_support_of_nonneg_ae hnonneg hint).2 hsupp

/-- The Rayleigh supremum of a positive-dimensional test space is nonnegative. -/
@[category API, AMS 35 58]
lemma rayleighSup_nonneg (g : SmoothMetricT2) {V : Set (ℝ × ℝ → ℝ)}
    (hV : IsTestSubspace V) (hdim : HasDimExactly 1 V) : 0 ≤ rayleighSup g V := by
  obtain ⟨f, hfV, hfind, -⟩ := hdim
  have hfne : f 0 ≠ 0 := by
    intro hzero
    have hsum : (fun p => ∑ i : Fin 1, (1 : ℝ) * f i p) = 0 := by
      funext p
      simp [hzero]
    have := hfind (fun _ => (1 : ℝ)) hsum 0
    simp at this
  have hl2 : l2NormSq g (f 0) ≠ 0 :=
    (l2NormSq_pos_of_ne_zero g (hV.1 _ (hfV 0)) hfne).ne'
  have hray : 0 ≤ rayleigh g (f 0) := rayleigh_nonneg g (f 0)
  by_cases hba : BddAbove {s | ∃ f ∈ V, l2NormSq g f ≠ 0 ∧ s = rayleigh g f}
  · exact hray.trans (le_csSup hba ⟨f 0, hfV 0, hl2, rfl⟩)
  · have hsup : rayleighSup g V = 0 := by
      rw [rayleighSup, Real.sSup_def]
      simp [hba]
    simp [hsup]

/-- The flat unit torus has area $1$. -/
@[category test, AMS 35 58]
theorem area_flatMetric : area flatMetric = 1 := by
  have hsqrt : sqrtDet flatMetric = fun _ => (1 : ℝ) := by
    funext p
    simp [sqrtDet, metricDet, flatMetric]
  rw [area, hsqrt, setIntegral_const, Measure.real, volume_fundamentalSquare]
  simp

/-- The Laplace–Beltrami operator annihilates constant functions. -/
@[category test, AMS 35 58]
theorem laplaceBeltrami_const (g : SmoothMetricT2) (c : ℝ) :
    laplaceBeltrami g (fun _ => c) = 0 := by
  funext p
  have hsx : fluxX g (fun _ => c) = fun _ => (0 : ℝ) := by
    funext q
    simp [fluxX, partialX_const, partialY_const]
  have hsy : fluxY g (fun _ => c) = fun _ => (0 : ℝ) := by
    funext q
    simp [fluxY, partialX_const, partialY_const]
  simp [laplaceBeltrami, hsx, hsy, partialX, partialY]

/-- The Rayleigh quotient of a nonzero constant function is zero. -/
@[category test, AMS 35 58]
theorem rayleigh_const (g : SmoothMetricT2) {c : ℝ} (hc : c ≠ 0) :
    rayleigh g (fun _ => c) = 0 := by
  have henergy : dirichletEnergy g (fun _ => c) = 0 := by
    unfold dirichletEnergy
    have hzero :
        (fun p =>
          (inv11 g p * partialX (fun _ => c) p ^ 2 +
            2 * inv12 g p * partialX (fun _ => c) p * partialY (fun _ => c) p +
            inv22 g p * partialY (fun _ => c) p ^ 2) * sqrtDet g p) =
          fun _ => (0 : ℝ) := by
      funext p
      simp [partialX_const, partialY_const]
    rw [hzero]
    simp
  have hl2 : l2NormSq g (fun _ => c) ≠ 0 := by
    have hpos : 0 < l2NormSq g (fun _ => c) :=
      l2NormSq_pos_of_ne_zero g ⟨contDiff_const, fun _ _ _ _ => rfl⟩ (by
        intro h
        have := congrFun h (0, 0)
        exact hc (by simpa using this))
    exact hpos.ne'
  have _hl2 := hl2
  rw [rayleigh, henergy, zero_div]

/-- The first eigenvalue of every smooth metric on the torus is zero. -/
@[category test, AMS 35 58]
theorem eigenvalue_zero (g : SmoothMetricT2) : eigenvalue g 0 = 0 := by
  have hconst_sub : IsTestSubspace constantFunctions := by
    refine ⟨?_, ⟨0, rfl⟩, ?_, ?_⟩
    · intro f hf
      obtain ⟨c, rfl⟩ := hf
      exact ⟨contDiff_const, fun _ _ _ _ => rfl⟩
    · intro f hf c
      obtain ⟨d, rfl⟩ := hf
      exact ⟨c * d, by funext p; rfl⟩
    · intro f hf h hh
      obtain ⟨c, rfl⟩ := hf
      obtain ⟨d, rfl⟩ := hh
      exact ⟨c + d, by funext p; rfl⟩
  have hconst_dim : HasDimExactly 1 constantFunctions := by
    refine ⟨fun _ => fun _ => (1 : ℝ), fun _ => ⟨1, rfl⟩, ?_, ?_⟩
    · intro c hc i
      have h0 := congrFun hc (0, 0)
      simp at h0
      fin_cases i
      simpa using h0
    · intro g hg
      obtain ⟨c, rfl⟩ := hg
      exact ⟨fun _ => c, by funext p; simp⟩
  have hray : rayleighSup g constantFunctions = 0 := by
    have hset :
        {r | ∃ f ∈ constantFunctions, l2NormSq g f ≠ 0 ∧ r = rayleigh g f} = {0} := by
      ext r
      constructor
      · intro hr
        obtain ⟨f, hf, hl2, rfl⟩ := hr
        obtain ⟨c, rfl⟩ := hf
        have hc : c ≠ 0 := by
          intro hc0
          apply hl2
          simp [l2NormSq, hc0]
        simp [rayleigh_const g hc]
      · intro hr
        have hr0 : r = 0 := hr
        subst hr0
        refine ⟨fun _ => (1 : ℝ), ⟨1, rfl⟩, ?_, (rayleigh_const g one_ne_zero).symm⟩
        have : 0 < l2NormSq g (fun _ => (1 : ℝ)) :=
          l2NormSq_pos_of_ne_zero g ⟨contDiff_const, fun _ _ _ _ => rfl⟩ (by
            intro h
            have := congrFun h (0, 0)
            simp at this)
        exact this.ne'
    simp [rayleighSup, hset]
  have hmem : (0 : ℝ) ∈ {r | ∃ V, IsTestSubspace V ∧ HasDimExactly 1 V ∧ r = rayleighSup g V} :=
    ⟨constantFunctions, hconst_sub, hconst_dim, hray.symm⟩
  have hbdd : BddBelow {r | ∃ V, IsTestSubspace V ∧ HasDimExactly 1 V ∧ r = rayleighSup g V} := by
    refine ⟨0, ?_⟩
    intro r hr
    obtain ⟨V, hV, hdim, rfl⟩ := hr
    exact rayleighSup_nonneg g hV hdim
  have hle : eigenvalue g 0 ≤ 0 := csInf_le hbdd hmem
  have hge : 0 ≤ eigenvalue g 0 := by
    refine le_csInf ⟨0, hmem⟩ ?_
    intro r hr
    obtain ⟨V, hV, hdim, rfl⟩ := hr
    exact rayleighSup_nonneg g hV hdim
  exact le_antisymm hle hge

/-- The conjectured bound increases by $8\pi$ when the index increases by one. -/
@[category test, AMS 35 58]
theorem kaoLaiOstingBound_succ (k : ℕ) :
    kaoLaiOstingBound (k + 1) = kaoLaiOstingBound k + 8 * π := by
  simp [kaoLaiOstingBound]
  ring

/--
[Kao–Lai–Osting conjecture](https://arxiv.org/pdf/1405.4944#page=37) (Conjecture 6.1) for
$k\ge 3$. The supremum of
$\lambda_k(\mathbb{T}^2,g)\,\operatorname{Area}(\mathbb{T}^2,g)$ over smooth Riemannian metrics on
the two-torus equals $8\pi^2/\sqrt{3}+8\pi(k-1)$.
-/
@[category research open, AMS 35 58]
theorem kao_lai_osting_conjecture (k : ℕ) (hk : 3 ≤ k) :
    normalizedEigenvalueSup k = ENNReal.ofReal (kaoLaiOstingBound k) := by
  sorry

end KaoLaiOstingConjecture
