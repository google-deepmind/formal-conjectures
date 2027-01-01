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
# 4D Yang–Mills Existence and Mass Gap (Clay Millennium Prize Problem)

This file formalizes the official Clay Millennium Prize Problem statement by Arthur Jaffe
and Edward Witten (2000): *"Quantum Yang-Mills Theory"*.

## Mathematical Structure
For any compact simple Lie group $G$, pure quantum Yang–Mills theory on four-dimensional
Minkowski spacetime $\mathbb{R}^{1,3}$ (or Euclidean spacetime $\mathbb{R}^4$) must:
1. Satisfy the **Wightman Axioms** on a complete, separable complex Hilbert space $\mathcal{H}$
   with a dense Poincaré-invariant linear domain $\mathcal{D} \subset \mathcal{H}$, a unitary
   representation of the restricted Poincaré group $\mathcal{P}_+^\uparrow$, unbounded
   symmetric and mutually commuting energy-momentum generators $P^\mu = (H, \mathbf{P})$ on
   $\mathcal{D}$ acting as strong spacetime translation derivatives (`HasDerivAt`) whose joint
   expectations lie in the closed forward light cone $\bar{V}_+$, a unique normalized
   zero-energy vacuum state $\Omega \in \mathcal{D}$ ($H\Omega = 0$), Poincaré covariance, and
   microcausality (spacelike commutativity).
2. Exhibit **Local Quantum Field Operators and Yang–Mills Short-Distance Dynamics**
   (Jaffe–Witten §4, p. 6):
   Local quantum field operators in dimension-filtered correspondence ($\dim \le d$) with
   gauge-invariant local differential polynomials in the curvature $F = dA + A \wedge A$ and
   its covariant derivatives (such as $\mathrm{Tr}(F_{\mu\nu}F^{\mu\nu})(x)$ and the
   symmetric conserved stress-energy tensor $T_{\mu\nu}(x)$ generating the Hamiltonian $H$),
   whose short-distance correlations and Operator Product Expansion (OPE) agree with the
   predictions of asymptotic freedom ($b_0 > 0$) and perturbative renormalization theory.
   (Non-local Wilson loop operators $W(\gamma, \chi)$ are deferred to a follow-up formalization.)
3. Exhibit a strictly positive **Mass Gap** $\Delta > 0$ on the orthogonal complement
   $(\mathbb{C}\Omega)^\perp \cap \mathcal{D}$:
   $$\forall \psi \in \mathcal{D},\, \langle \Omega, \psi \rangle = 0 \implies \|H\psi\| \ge \Delta \|\psi\|$$
4. Admit an equivalent **Osterwalder–Schrader Euclidean Framework** on $\mathbb{R}^4$
   (Osterwalder–Schrader I, pp. 88–89; II, pp. 282, 287) via Schwinger distributions $S_n$
   satisfying the uniform linear growth condition ($\text{E}0'$), multilinearity, $\mathrm{ISO}(4)$
   Euclidean invariance (E1), mixed-degree reflection positivity across $\{x^0 = 0\}$ (E2), permutation
   symmetry (E3), full multi-field exponential clustering with rate $m > 0$ (E4), and integral
   compatibility on non-coincident configurations.

## References
* Jaffe, A., & Witten, E. (2000). *Quantum Yang-Mills Theory*. Clay Mathematics Institute.
* Osterwalder, K., & Schrader, R. (1973, 1975). *Axioms for Euclidean Green's Functions I & II*.
  Communications in Mathematical Physics, 31(2), 83–112; 42(3), 281–305.
* Streater, R. F., & Wightman, A. S. (1964). *PCT, Spin and Statistics, and All That*.
-/

@[expose] public section

open scoped Real InnerProductSpace Topology Matrix BigOperators
open scoped SchwartzMap
open MeasureTheory
open TopologicalSpace

namespace YangMills

/- ### 1. Compact Simple Gauge Groups and Representation Characters -/

/-- A conjugacy-invariant class function (representation character) on a gauge group `G`. -/
structure ClassFunction (G : Type*) [Group G] where
  toFun : G → ℂ
  conj_invariant : ∀ g h : G, toFun (g * h * g⁻¹) = toFun h

/-- Complex-conjugate (dual unitary representation) character $\bar{\chi}(g) = \overline{\chi(g)}$. -/
def ClassFunction.conj {G : Type*} [Group G] (chi : ClassFunction G) : ClassFunction G where
  toFun := fun g => starRingEnd ℂ (chi.toFun g)
  conj_invariant := fun g h => by rw [chi.conj_invariant]

/-- Constant (trivial-representation multiple) class function $g \mapsto c$. -/
def ClassFunction.const (G : Type*) [Group G] (c : ℂ) : ClassFunction G where
  toFun := fun _ => c
  conj_invariant := fun _ _ => rfl

/-- A compact, connected, non-abelian simple Lie group acting as the internal gauge symmetry group $G$
(Arthur Jaffe & Edward Witten, 2000, §4, p. 6; Howard Georgi, "Lie Algebras in Particle Physics", Ch. 1 & 2).
Formulated as a `Prop`-valued class requiring:
1. Compactness of the underlying group space (`is_compact`),
2. Connectedness of the underlying group space (`is_connected`),
3. Non-abelianity (`non_abelian`),
4. Simplicity up to the discrete center: every normal subgroup is either $\top$ or contained in the finite discrete center $Z(G)$ (`normal_subgroups_central`),
5. Finiteness of the center $Z(G)$ (`finite_center`),
6. Existence of a non-trivial fundamental representation character $\chi_{\mathrm{fund}}$ of dimension $\ge 2$ (`has_fundamental_character`),
7. An actual compatible Lie-group structure on $G$ (`admits_lie_group`), modeled on a finite-dimensional Euclidean space,
8. A compatible algebraic-topological Lie algebra condition (`has_lie_algebra`): existence of an associated finite-dimensional real Lie algebra $\mathfrak{g} = \mathrm{Lie}(G)$ endowed with its canonical real normed space topology (`NormedAddCommGroup`, `NormedSpace ℝ`), an exponential map generating 1-parameter subgroups that is a genuine local homeomorphism at the origin with a continuous local inverse $\log$, and an adjoint representation whose infinitesimal generator recovers the Lie bracket $\mathrm{ad}_X(Y) = [X, Y]$. -/
class CompactSimpleLieGroup (G : Type*) [TopologicalSpace G] [Group G] : Prop extends
    IsTopologicalGroup G where
  /-- Compactness of the underlying group space $G$ -/
  is_compact : IsCompact (Set.univ : Set G)
  /-- Connectedness of the underlying group space $G$ -/
  is_connected : IsConnected (Set.univ : Set G)
  /-- $G$ is non-abelian -/
  non_abelian : ∃ g h : G, g * h ≠ h * g
  /-- Simplicity up to the discrete center: every normal subgroup is either $\top$ or finite central -/
  normal_subgroups_central :
    ∀ (N : Subgroup G), N.Normal → N = ⊤ ∨ (N ≤ Subgroup.center G ∧ Finite N)
  /-- The discrete center $Z(G)$ is finite -/
  finite_center : Finite (Subgroup.center G)
  /-- Existence of a non-trivial fundamental representation character $\chi_{\mathrm{fund}}$ of dimension $\ge 2$ -/
  has_fundamental_character :
    ∃ χ : ClassFunction G, 2 ≤ (χ.toFun 1).re ∧ ∃ g : G, χ.toFun g ≠ χ.toFun 1
  /-- $G$ admits an actual compatible real-analytic Lie group structure modeled on a finite-dimensional Euclidean space -/
  admits_lie_group : AdmitsLieGroupStructure G
  /-- Compatible algebraic-topological Lie algebra condition: existence of an associated finite-dimensional real
      Lie algebra $\mathfrak{g} = \mathrm{Lie}(G)$ endowed with its canonical real normed space topology,
      an exponential map generating 1-parameter subgroups that is a genuine local homeomorphism at the origin with
      continuous local inverse $\log$, and an adjoint representation whose infinitesimal generator recovers the Lie bracket. -/
  has_lie_algebra :
    ∃ (Lie : Type) (_ : LieRing Lie) (_ : LieAlgebra ℝ Lie) (_ : FiniteDimensional ℝ Lie)
      (_ : NormedAddCommGroup Lie) (_ : NormedSpace ℝ Lie) (_ : ContinuousSMul ℝ Lie)
      (adjoint_action : G → Lie →ₗ[ℝ] Lie)
      (exp : Lie → G) (log : G → Lie),
      1 < Module.finrank ℝ Lie ∧
      Continuous exp ∧ exp 0 = 1 ∧
      (∀ (x : Lie) (s t : ℝ), exp ((s + t) • x) = exp (s • x) * exp (t • x)) ∧
      adjoint_action 1 = LinearMap.id ∧
      (∀ (g h : G) (X : Lie), adjoint_action (g * h) X = adjoint_action g (adjoint_action h X)) ∧
      (∀ (g : G) (X Y : Lie), adjoint_action g ⁅X, Y⁆ = ⁅adjoint_action g X, adjoint_action g Y⁆) ∧
      (∀ (g : G) (X : Lie), exp (adjoint_action g X) = g * exp X * g⁻¹) ∧
      (∀ X Y : Lie, HasDerivAt (fun t : ℝ => adjoint_action (exp (t • X)) Y) ⁅X, Y⁆ 0) ∧
      ∃ (U : Set Lie) (V : Set G),
        IsOpen U ∧ (0 : Lie) ∈ U ∧ IsOpen V ∧ (1 : G) ∈ V ∧
        Set.BijOn exp U V ∧ ContinuousOn log V ∧
        (∀ x ∈ U, log (exp x) = x) ∧ (∀ g ∈ V, exp (log g) = g) ∧
        ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set Lie⦄, IsOpen O → x ∈ O →
          exp '' (U ∩ O) ∈ nhds (exp x)

/-- The Special Unitary Group $\mathrm{SU}(N)$ for $N \ge 2$, defined via Mathlib's
`Matrix.specialUnitaryGroup (Fin N) ℂ` (unitary $N \times N$ complex matrices of determinant $1$). -/
abbrev SUN (N : ℕ) : Type := Matrix.specialUnitaryGroup (Fin N) ℂ

/-- Canonical $\mathrm{SU}(2)$ Yang–Mills gauge group -/
abbrev SU2 : Type := SUN 2

/-- Canonical $\mathrm{SU}(3)$ Quantum Chromodynamics (QCD) gauge group -/
abbrev SU3 : Type := SUN 3

instance : Fact (2 ≤ 2) := ⟨le_rfl⟩
instance : Fact (2 ≤ 3) := ⟨by omega⟩

/-- Real part of complex star multiplication by self equals squared norm. -/
@[category research solved, AMS 22]
theorem complex_star_mul_self_re (z : ℂ) : (star z * z).re = ‖z‖ ^ 2 := by
  rw [Complex.sq_norm, Complex.normSq_apply, RCLike.star_def,
      Complex.mul_re, Complex.conj_re, Complex.conj_im]
  ring

/-- Compactness of SU(N) in the matrix Euclidean topology for all N. -/
@[category research solved, AMS 22]
theorem sun_is_compact (N : ℕ) : IsCompact (Set.univ : Set (SUN N)) := by
  have h_comp : CompactSpace (SUN N) := by
    let S : Set (Matrix (Fin N) (Fin N) ℂ) :=
      {A | star A * A = 1} ∩ {A | Matrix.det A = 1}
    have hS_eq : (Matrix.specialUnitaryGroup (Fin N) ℂ : Set (Matrix (Fin N) (Fin N) ℂ)) = S := by
      ext A
      simp [S, Matrix.mem_specialUnitaryGroup_iff, Matrix.mem_unitaryGroup_iff']
    have h_closed : IsClosed S := by
      refine IsClosed.inter ?_ ?_
      · exact isClosed_eq (continuous_star.mul continuous_id) continuous_const
      · exact isClosed_eq (Continuous.matrix_det continuous_id) continuous_const
    let B : Set (Matrix (Fin N) (Fin N) ℂ) :=
      Set.univ.pi fun _ => Set.univ.pi fun _ => Metric.closedBall (0 : ℂ) 1
    have hB_compact : IsCompact B :=
      isCompact_univ_pi fun _ => isCompact_univ_pi fun _ => isCompact_closedBall (0 : ℂ) 1
    have hS_compact : IsCompact S := by
      refine IsCompact.of_isClosed_subset hB_compact h_closed ?_
      intro A hA i _ j _
      simp only [Metric.mem_closedBall, dist_zero_right]
      have h_unit : (star A * A) j j = 1 := by
        rw [hA.1]
        simp
      have h_diag : (star A * A) j j = ∑ k : Fin N, star (A k j) * A k j := by
        simp [Matrix.mul_apply]
      have h_re := congrArg Complex.re (h_diag.symm.trans h_unit)
      have h_sum_re : (∑ k : Fin N, star (A k j) * A k j).re = ∑ k : Fin N, (star (A k j) * A k j).re :=
        Complex.re_sum (Finset.univ) (fun k => star (A k j) * A k j)
      have h_sum_sq : (∑ k : Fin N, ‖A k j‖ ^ 2) = 1 := by
        rw [h_sum_re] at h_re
        have h_each : ∀ k : Fin N, (star (A k j) * A k j).re = ‖A k j‖ ^ 2 :=
          fun k => complex_star_mul_self_re (A k j)
        simp_rw [h_each] at h_re
        rw [Complex.one_re] at h_re
        exact h_re
      have h_le : ‖A i j‖ ^ 2 ≤ 1 := by
        have h_sum_ge : ‖A i j‖ ^ 2 ≤ ∑ k : Fin N, ‖A k j‖ ^ 2 :=
          Finset.single_le_sum (f := fun k => ‖A k j‖ ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        linarith [h_sum_ge, h_sum_sq]
      nlinarith [norm_nonneg (A i j)]
    rw [← hS_eq] at hS_compact
    exact isCompact_iff_compactSpace.mp hS_compact
  exact isCompact_univ

/-- Canonical topological group instance on $\mathrm{SU}(N)$ induced from matrix multiplication and adjoint involution. -/
instance (priority := high) sun_isTopologicalGroup (N : ℕ) :
    IsTopologicalGroup (SUN N) where
  continuous_mul :=
    continuous_induced_rng.mpr
      ((continuous_subtype_val.comp continuous_fst).mul
        (continuous_subtype_val.comp continuous_snd))
  continuous_inv :=
    continuous_induced_rng.mpr (continuous_star.comp continuous_subtype_val)

/-- Standard Lie-theoretic theorem: For every $N \ge 2$, the special unitary group $\mathrm{SU}(N)$
is a compact, connected, non-abelian simple Lie group with finite center $\mathbb{Z}/N\mathbb{Z}$,
Lie algebra $\mathfrak{su}(N)$, and trace character of dimension $N \ge 2$. -/
@[category textbook, AMS 22]
theorem sun_compactSimpleLieGroup (N : ℕ) [Fact (2 ≤ N)] :
    CompactSimpleLieGroup (SUN N) := by
  sorry

attribute [instance] sun_compactSimpleLieGroup

/- ### 2. Spacetime Geometry, WithLp Coercions, and the Poincaré Group -/

/-- Four-dimensional Euclidean / Minkowski coordinate space wrapped in Mathlib's `EuclideanSpace`. -/
abbrev EuclideanSpace4 := EuclideanSpace ℝ (Fin 4)

/-- Alias for Minkowski 4-vectors. -/
abbrev MinkowskiSpace := EuclideanSpace ℝ (Fin 4)

/-- Coercion from `EuclideanSpace ℝ (Fin 4)` (`WithLp 2 (Fin 4 → ℝ)`) to raw coordinates `Fin 4 → ℝ`. -/
def toCoords (x : EuclideanSpace4) : Fin 4 → ℝ :=
  WithLp.equiv 2 (Fin 4 → ℝ) x

/-- Coercion from raw coordinates `Fin 4 → ℝ` to `EuclideanSpace ℝ (Fin 4)`. -/
def ofCoords (v : Fin 4 → ℝ) : EuclideanSpace4 :=
  (WithLp.equiv 2 (Fin 4 → ℝ)).symm v

/-- Explicit constructor for a 4-vector $(t, x, y, z) \in \mathbb{R}^4$ using Mathlib's
vector notation `![t, x, y, z]`, avoiding non-exhaustive `Fin 4` pattern matching. -/
def vec4 (t x y z : ℝ) : EuclideanSpace4 :=
  ofCoords ![t, x, y, z]

/-- Pure spatial translation vector along spatial axis `i ∈ {0, 1, 2}` (coordinate `Fin.succ i`). -/
def spatialVec (i : Fin 3) (s : ℝ) : EuclideanSpace4 :=
  ofCoords (Pi.single (Fin.succ i) s)

/-- Euclidean time reflection $\theta(x^0, x^1, x^2, x^3) = (-x^0, x^1, x^2, x^3)$. -/
def timeReflect (x : EuclideanSpace4) : EuclideanSpace4 :=
  let c := toCoords x
  vec4 (-(c 0)) (c 1) (c 2) (c 3)

/-- Affine transformation $x \mapsto v + R x$ on `EuclideanSpace4`. -/
def euclideanTransform (R : Matrix (Fin 4) (Fin 4) ℝ) (v x : EuclideanSpace4) : EuclideanSpace4 :=
  ofCoords (fun μ => toCoords v μ + R.mulVec (toCoords x) μ)

/-- Translation of a configuration `Y : Fin m → EuclideanSpace4` by `a : EuclideanSpace4`. -/
def translateConfig {m : ℕ} (a : EuclideanSpace4) (Y : Fin m → EuclideanSpace4) :
    Fin m → EuclideanSpace4 :=
  fun j => ofCoords (fun μ => toCoords (Y j) μ + toCoords a μ)

/-- The Minkowski metric tensor $\eta = \mathrm{diag}(1, -1, -1, -1)$. -/
def minkowskiMetric : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (toCoords (vec4 1 (-1) (-1) (-1)))

/-- Complex Wick rotation matrix $W = \mathrm{diag}(i, 1, 1, 1)$ intertwining Euclidean $\mathrm{SO}(4)$
    and complexified Lorentz $\mathrm{SO}(1,3;\mathbb{C})$. -/
def wickMatrix : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![Complex.I, 1, 1, 1]

/-- Inverse complex Wick rotation matrix $W^{-1} = \mathrm{diag}(-i, 1, 1, 1)$. -/
def wickMatrixInv : Matrix (Fin 4) (Fin 4) ℂ :=
  Matrix.diagonal ![-Complex.I, 1, 1, 1]

/-- Time-reflection matrix $\theta = \mathrm{diag}(-1, 1, 1, 1)$ on $\mathbb{R}^4$. -/
def timeReflectMatrix : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.diagonal (toCoords (vec4 (-1) 1 1 1))

/-- Wick-rotated complex Lorentz matrix $\tilde{R} = W R W^{-1}$ for a Euclidean matrix $R \in \mathrm{SO}(4)$.
    Agrees identically with $R$ on the overlap $\mathrm{SO}(3) = \mathrm{SO}(4) \cap \mathrm{SO}^+(1,3)$
    and satisfies $\tilde{R}^T \eta \tilde{R} = \eta$. -/
def wickRotateMatrix (R : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 4) (Fin 4) ℂ :=
  wickMatrix * R.map Complex.ofReal * wickMatrixInv

/-- Complexification of the Minkowski metric preserves $\eta$ under the Wick-rotated
    $\mathrm{SO}(4)$ action: $(W R W^{-1})^T \eta_{\mathbb{C}} (W R W^{-1}) = \eta_{\mathbb{C}}$. -/
@[category API, AMS 15]
theorem wickRotateMatrix_preserves_minkowski (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.transpose * R = 1) :
    (wickRotateMatrix R).transpose * minkowskiMetric.map Complex.ofReal * wickRotateMatrix R =
      minkowskiMetric.map Complex.ofReal := by
  have hW_mul :
      wickMatrix.transpose * minkowskiMetric.map Complex.ofReal * wickMatrix = -(1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [wickMatrix, minkowskiMetric, vec4, ofCoords, toCoords, Matrix.mul_apply,
        Matrix.diagonal_apply]
  have hWinv_mul :
      wickMatrixInv.transpose * wickMatrixInv = -(minkowskiMetric.map Complex.ofReal) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [wickMatrixInv, minkowskiMetric, vec4, ofCoords, toCoords, Matrix.mul_apply,
        Matrix.diagonal_apply]
  have hRc : (R.map Complex.ofReal).transpose * R.map Complex.ofReal = 1 := by
    ext i j
    have hij := congrFun (congrFun hR i) j
    have hsum :
        ((R.map Complex.ofReal).transpose * R.map Complex.ofReal) i j =
          ((R.transpose * R) i j : ℂ) := by
      simp [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply]
    rw [hsum, hij]
    simp only [Matrix.one_apply]
    split_ifs <;> simp
  unfold wickRotateMatrix
  calc (wickMatrix * R.map Complex.ofReal * wickMatrixInv).transpose *
          minkowskiMetric.map Complex.ofReal *
          (wickMatrix * R.map Complex.ofReal * wickMatrixInv)
      = wickMatrixInv.transpose *
          ((R.map Complex.ofReal).transpose *
            (wickMatrix.transpose * minkowskiMetric.map Complex.ofReal * wickMatrix) *
            R.map Complex.ofReal) *
          wickMatrixInv := by
        simp [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = wickMatrixInv.transpose *
          (-((R.map Complex.ofReal).transpose * R.map Complex.ofReal)) *
          wickMatrixInv := by
        rw [hW_mul]
        simp [Matrix.mul_assoc]
    _ = -(wickMatrixInv.transpose * wickMatrixInv) := by
        rw [hRc]
        simp
    _ = minkowskiMetric.map Complex.ofReal := by
        rw [hWinv_mul, neg_neg]

/-- Minkowski inner product $\eta(x, y) = x^0 y^0 - \mathbf{x} \cdot \mathbf{y}$. -/
def minkowskiInner (x y : MinkowskiSpace) : ℝ :=
  let cx := toCoords x
  let cy := toCoords y
  cx 0 * cy 0 - (cx 1 * cy 1 + cx 2 * cy 2 + cx 3 * cy 3)

/-- The closed forward light cone $\bar{V}_+ = \{ p \in \mathbb{R}^{1,3} \mid p^0 \ge 0 \wedge \eta(p,p) \ge 0 \}$. -/
def ClosedForwardLightCone : Set MinkowskiSpace :=
  { p | 0 ≤ toCoords p 0 ∧ 0 ≤ minkowskiInner p p }

/-- Two spacetime points $x, y$ are spacelike separated if $\eta(x - y, x - y) < 0$. -/
def SpacelikeSeparated (x y : MinkowskiSpace) : Prop :=
  let diff := ofCoords (fun μ => toCoords x μ - toCoords y μ)
  minkowskiInner diff diff < 0

/-- The restricted Poincaré group $\mathcal{P}_+^\uparrow = \mathbb{R}^{1,3} \rtimes \mathrm{SO}^+(1,3)$.
Enforces Minkowski metric preservation $\Lambda^T \eta \Lambda = \eta$, properness $\det \Lambda = 1$,
and orthochronicity $\Lambda^0{}_0 \ge 1$. -/
structure PoincareGroup where
  translation : MinkowskiSpace
  lorentz : Matrix (Fin 4) (Fin 4) ℝ
  preserves_metric : lorentz.transpose * minkowskiMetric * lorentz = minkowskiMetric
  is_proper : Matrix.det lorentz = 1
  is_orthochronous : 1 ≤ lorentz 0 0

/-- Identity element of the Poincaré group. -/
def PoincareGroup.id : PoincareGroup where
  translation := vec4 0 0 0 0
  lorentz := 1
  preserves_metric := by simp
  is_proper := Matrix.det_one
  is_orthochronous := le_rfl

/-- Pure spacetime translation $(a, I) \in \mathcal{P}_+^\uparrow$. -/
def PoincareGroup.ofTranslation (a : MinkowskiSpace) : PoincareGroup where
  translation := a
  lorentz := 1
  preserves_metric := by simp
  is_proper := Matrix.det_one
  is_orthochronous := le_rfl

/-- Semidirect product relation $(a_1, \Lambda_1) \cdot (a_2, \Lambda_2) = (a_1 + \Lambda_1 a_2, \Lambda_1 \Lambda_2)$
    on `PoincareGroup`, defined without `sorry`. -/
def PoincareGroup.IsProduct (g1 g2 g3 : PoincareGroup) : Prop :=
  g3.translation = euclideanTransform g1.lorentz g1.translation g2.translation ∧
  g3.lorentz = g1.lorentz * g2.lorentz

/-- Two Schwartz test functions on Minkowski spacetime have spacelike separated supports
    if every point where $f(x) \neq 0$ is spacelike separated from every point where $g(y) \neq 0$. -/
def SchwartzSpacelikeSeparated (f g : SchwartzMap MinkowskiSpace ℂ) : Prop :=
  ∀ x y : MinkowskiSpace, f x ≠ 0 → g y ≠ 0 → SpacelikeSeparated x y

/- ### 2b. Classical Gauge-Invariant Curvature Polynomials and Perturbative UV Data -/

/-- Specification of the graded commutative algebra of classical gauge-invariant local differential polynomials
in the Lie-algebra-valued Yang–Mills curvature two-form $F_{\mu\nu} = \partial_\mu A_\nu - \partial_\nu A_\mu + [A_\mu, A_\nu]$
and its covariant derivatives $D_{\alpha_1} \cdots D_{\alpha_k} F_{\mu\nu}$ (Jaffe–Witten §4, p. 6).
Includes:
- An associative, commutative $\mathbb{C}$-algebra structure (`CommRing Poly`, `Algebra ℂ Poly`),
- Scaling dimension filtration ($\dim(1) = 0$, $\dim(P \cdot Q) = \dim(P) + \dim(Q)$, $\dim(P + Q) \le \max(\dim P, \dim Q)$),
- Space of $\mathfrak{g}$-valued differential generators `LiePoly` with adjoint action of $G$,
- Antisymmetric curvature 2-form $F_{\mu\nu} = -F_{\nu\mu}$ of scaling dimension $2$,
- Covariant derivative generators $D_\alpha$ of scaling dimension $1$ commuting with gauge transformations,
- Gauge-invariant trace pairing and higher $\mathrm{Ad}(G)$-invariant multilinear contractions mapping Lie polynomials to gauge-invariant polynomials in `Poly`,
- Distinguished scalar Lagrangian density $\mathrm{Tr}(F_{\mu\nu}F^{\mu\nu})$ of scaling dimension $4$,
- Distinguished symmetric classical stress-energy tensor $T_{\mu\nu}$ of scaling dimension $4$,
- Perturbative short-distance renormalization group data strictly governed by the 1-loop asymptotic
  freedom beta-function coefficient $b_0 = \frac{11 C_2(G)}{48\pi^2} > 0$ and anomalous dimension constraints. -/
structure CurvaturePolynomialAlgebra (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G] where
  /-- Type of classical gauge-invariant local differential polynomials in $(F, D F, D^2 F, \dots)$ -/
  Poly : Type
  [commRing : CommRing Poly]
  [algebra : Algebra ℂ Poly]
  [nontrivial : Nontrivial Poly]

  /-- Star involution / Hermitian conjugation on classical curvature polynomials -/
  conj : Poly → Poly
  conj_involutive : ∀ P : Poly, conj (conj P) = P
  conj_one : conj 1 = 1
  conj_add : ∀ P Q : Poly, conj (P + Q) = conj P + conj Q
  conj_mul : ∀ P Q : Poly, conj (P * Q) = conj P * conj Q
  conj_smul : ∀ (c : ℂ) (P : Poly), conj (c • P) = starRingEnd ℂ c • conj P

  /-- Ascending $\mathbb{N}$-filtration $\mathcal{F}_d \mathcal{P}$ on gauge-invariant curvature polynomials -/
  polyFiltration : ℕ → Submodule ℂ Poly
  polyFiltration_mono : Monotone polyFiltration

  /-- Classical mass/scaling dimension $\dim(P) \in \mathbb{N}$ ($\dim(F_{\mu\nu}) = 2$, $\dim(D_\mu) = 1$) -/
  classicalDim : Poly → ℕ
  dim_zero : classicalDim 0 = 0
  dim_one : classicalDim 1 = 0
  dim_conj : ∀ P : Poly, classicalDim (conj P) = classicalDim P
  dim_smul : ∀ (c : ℂ) (P : Poly), c ≠ 0 → classicalDim (c • P) = classicalDim P

  /-- Exact bidirectional bridge linking filtration and scaling dimension:
      $P \in \mathcal{F}_d \mathcal{P} \iff \dim(P) \le d$, sealing disconnection exploits -/
  mem_polyFiltration_iff_dim_le : ∀ (d : ℕ) (P : Poly), P ∈ polyFiltration d ↔ classicalDim P ≤ d

  /-- Ultrametric subadditivity under addition -/
  dim_add_le : ∀ P Q : Poly, classicalDim (P + Q) ≤ max (classicalDim P) (classicalDim Q)
  /-- Multiplicative subadditivity holding unconditionally (including at zero) -/
  dim_mul_le : ∀ P Q : Poly, classicalDim (P * Q) ≤ classicalDim P + classicalDim Q
  /-- Exact logarithmic additivity on non-zero polynomials (consistent at zero) -/
  dim_mul : ∀ P Q : Poly, P ≠ 0 → Q ≠ 0 → P * Q ≠ 0 →
    classicalDim (P * Q) = classicalDim P + classicalDim Q

  /-- Finite-dimensional real Lie algebra $\mathfrak{g} = \mathrm{Lie}(G)$ of the gauge group $G$ -/
  Lie : Type
  [lieRingLie : LieRing Lie]
  [lieAlgebraLie : LieAlgebra ℝ Lie]
  [finDimLie : FiniteDimensional ℝ Lie]
  /-- Canonical vector-space topology on `Lie` (uniquely forced by `FiniteDimensional ℝ Lie`
      together with `IsTopologicalAddGroup` and `ContinuousSMul ℝ Lie` in Mathlib) -/
  [topologicalSpaceLie : TopologicalSpace Lie]
  [t2SpaceLie : T2Space Lie]
  [topologicalAddGroupLie : IsTopologicalAddGroup Lie]
  [continuousSMulLie : ContinuousSMul ℝ Lie]

  /-- Adjoint action of $G$ on $\mathfrak{g}$ as Lie algebra automorphisms -/
  adjoint_action : G → Lie →ₗ[ℝ] Lie
  adjoint_action_one : adjoint_action 1 = LinearMap.id
  adjoint_action_mul : ∀ (g h : G) (X : Lie),
    adjoint_action (g * h) X = adjoint_action g (adjoint_action h X)
  adjoint_action_bracket : ∀ (g : G) (X Y : Lie),
    adjoint_action g ⁅X, Y⁆ = ⁅adjoint_action g X, adjoint_action g Y⁆

  /-- Normalized invariant positive-definite inner product $\langle X, Y \rangle_{\mathfrak{g}}$ -/
  lie_inner : Lie →ₗ[ℝ] Lie →ₗ[ℝ] ℝ
  lie_inner_symm : ∀ X Y : Lie, lie_inner X Y = lie_inner Y X
  lie_inner_pos : ∀ X : Lie, X ≠ 0 → 0 < lie_inner X X
  lie_inner_ad_inv : ∀ (g : G) (X Y : Lie),
    lie_inner (adjoint_action g X) (adjoint_action g Y) = lie_inner X Y

  /-- Canonical scale lock via a minimal (Dynkin index 1 / long-root) $\mathfrak{su}(2)$
      generator triple $(X, Y, Z)$ of unit norm $\langle X, X \rangle_{\mathfrak{g}} = 1$,
      minimizing $\langle X', X' \rangle_{\mathfrak{g}}$ over all non-zero $\mathfrak{su}(2)$ triples:
      $[X, Y] = Z, [Y, Z] = X, [Z, X] = Y$.
      This distinguishes the minimal root $\mathfrak{su}(2)$ subalgebra from higher-spin
      Dynkin embeddings (such as the principal $\mathfrak{so}(3)$ in $\mathfrak{su}(3)$),
      uniquely locking $C_2(\mathrm{SU}(N)) = N$ without any index ambiguity. -/
  su2_triple : ∃ (X Y Z : Lie),
    ⁅X, Y⁆ = Z ∧ ⁅Y, Z⁆ = X ∧ ⁅Z, X⁆ = Y ∧ lie_inner X X = 1 ∧
    ∀ X' Y' Z' : Lie, X' ≠ 0 → ⁅X', Y'⁆ = Z' → ⁅Y', Z'⁆ = X' → ⁅Z', X'⁆ = Y' →
      1 ≤ lie_inner X' X'

  /-- Adjoint quadratic Casimir invariant $C_2(G) \in \mathbb{N}$ of $G$ ($C_2(\mathrm{SU}(N)) = N$) -/
  casimir_adjoint : ℕ
  casimir_adjoint_pos : 2 ≤ casimir_adjoint

  /-- Intrinsic Killing trace identity: $\mathrm{Tr}(\mathrm{ad}_X \circ \mathrm{ad}_Y) = - C_2(G) \langle X, Y \rangle_{\mathfrak{g}}$.
      Combined with `su2_triple`, this uniquely and intrinsically determines $C_2(G)$ without any rescaling freedom. -/
  killing_casimir_identity : ∀ X Y : Lie,
    let adX := LieAlgebra.ad ℝ Lie X
    let adY := LieAlgebra.ad ℝ Lie Y
    LinearMap.trace ℝ Lie (adX.comp adY) = - (casimir_adjoint : ℝ) * lie_inner X Y

  /-- Exponential map $\exp : \mathfrak{g} \to G$ -/
  exp : Lie → G
  exp_zero : exp 0 = 1
  exp_add_of_commute : ∀ X Y : Lie, ⁅X, Y⁆ = 0 → exp (X + Y) = exp X * exp Y
  exp_continuous : Continuous exp

  /-- Local homeomorphism at the origin: locks the topological dimension $\dim_{\mathbb{R}}(\mathrm{Lie})$
      to the manifold dimension of $G$ around $1 \in G$ (by invariance of domain). -/
  exp_local_homeomorph :
    ∃ (U : Set Lie) (V : Set G),
      IsOpen U ∧ (0 : Lie) ∈ U ∧ IsOpen V ∧ (1 : G) ∈ V ∧
      Set.BijOn exp U V ∧ ContinuousOn exp U ∧
      ∀ ⦃x⦄, x ∈ U → ∀ ⦃O : Set Lie⦄, IsOpen O → x ∈ O →
        exp '' (U ∩ O) ∈ nhds (exp x)

  /-- Universal property of $\mathfrak{g} = \mathrm{Lie}(G)$: every continuous 1-parameter
      subgroup $\gamma : \mathbb{R} \to G$ is uniquely generated by a vector $X \in \mathrm{Lie}$. -/
  exp_one_param_bijection :
    ∀ γ : Multiplicative ℝ →* G, Continuous γ →
      ∃! X : Lie, ∀ t : ℝ, γ (Multiplicative.ofAdd t) = exp (t • X)

  /-- Adjoint conjugation identity: $g \exp(X) g^{-1} = \exp(\mathrm{Ad}_g(X))$ -/
  exp_adjoint_conj : ∀ (g : G) (X : Lie),
    exp (adjoint_action g X) = g * exp X * g⁻¹

  /-- Infinitesimal generator of `adjoint_action`: differentiating $\mathrm{Ad}_{\exp(tX)}(Y)$
      at $t = 0$ recovers the exact Lie bracket $\mathrm{ad}_X(Y) = ⁅X, Y⁆$, uniquely locking both
      the vector addition `+` and Lie bracket `⁅·, ·⁆` on `Lie` to the group structure of $G$. -/
  hasDerivAt_adjoint_exp : ∀ X Y : Lie,
    HasDerivAt (fun t : ℝ => adjoint_action (exp (t • X)) Y) ⁅X, Y⁆ 0

  /-- One-loop asymptotic freedom coefficient $b_0 = \frac{11 C_2(G)}{48\pi^2} > 0$ strictly determined by $G$ -/
  beta_b0 : ℝ
  beta_b0_eq : beta_b0 = (11 * (casimir_adjoint : ℝ)) / (48 * Real.pi ^ 2)
  beta_b0_pos : 0 < beta_b0

  /-- Universal commutative differential polynomial algebra $\mathcal{P}_{\mathrm{coord}} = \mathbb{C}[\partial^\alpha A_\mu^a]$
      in the classical connection jet coordinates -/
  CoordPoly : Type
  [commRingCoord : CommRing CoordPoly]
  [algebraCoord : Algebra ℂ CoordPoly]

  /-- Formal spacetime partial derivatives $\partial_\mu$ on coordinate differential polynomials -/
  coordDeriv : Fin 4 → CoordPoly →ₗ[ℂ] CoordPoly
  coordDeriv_comm : ∀ (μ ν : Fin 4) (f : CoordPoly),
    coordDeriv μ (coordDeriv ν f) = coordDeriv ν (coordDeriv μ f)
  coordDeriv_leibniz : ∀ (μ : Fin 4) (f g : CoordPoly),
    coordDeriv μ (f * g) = coordDeriv μ f * g + f * coordDeriv μ g

  /-- Classical gauge potential coordinate generators $A_\mu(X) = \langle X, A_\mu \rangle_{\mathfrak{g}} \in \mathcal{P}_{\mathrm{coord}}$ -/
  A_coord : Fin 4 → Lie →ₗ[ℝ] CoordPoly

  /-- Universal free differential-polynomial property of `CoordPoly`: any symmetric jet assignment
      $(\partial^\alpha A_\nu(X)) \mapsto \mathrm{jet}(\alpha, \nu, X) \in \mathbb{C}$ extends to a $\mathbb{C}$-algebra homomorphism -/
  coord_jet_universal : ∀ (jet : List (Fin 4) → Fin 4 → (Lie →ₗ[ℝ] ℂ)),
    (∀ (α β : List (Fin 4)), α.Perm β → jet α = jet β) →
    ∃ (ev : CoordPoly →+* ℂ),
      (∀ c : ℂ, ev (algebraMap ℂ CoordPoly c) = c) ∧
      (∀ (α : List (Fin 4)) (ν : Fin 4) (X : Lie),
        ev (α.foldr (fun μ P => coordDeriv μ P) (A_coord ν X)) = jet α ν X)

  /-- `CoordPoly` is generated as a differential $\mathbb{C}$-algebra by the connection components `A_coord` and `coordDeriv` -/
  CoordPoly_generated : ∀ (S : Subalgebra ℂ CoordPoly),
    (∀ (μ : Fin 4) (X : Lie), A_coord μ X ∈ S) →
    (∀ (μ : Fin 4) (f : CoordPoly), f ∈ S → coordDeriv μ f ∈ S) →
    S = ⊤

  /-- Faithful $\mathbb{C}$-algebra embedding of the gauge-invariant observable algebra `Poly` into `CoordPoly` -/
  poly_to_coord : Poly →+* CoordPoly
  poly_to_coord_injective : Function.Injective poly_to_coord
  poly_to_coord_algebraMap : ∀ c : ℂ,
    poly_to_coord (algebraMap ℂ Poly c) = algebraMap ℂ CoordPoly c

  /-- Space of $\mathfrak{g}$-valued classical covariant curvature differential polynomials -/
  LiePoly : Type
  [addCommGroupLie : AddCommGroup LiePoly]
  [moduleLie : Module ℂ LiePoly]
  [bracketLiePoly : Bracket LiePoly LiePoly]

  /-- Faithful coordinate component evaluation $\Phi \mapsto (X \mapsto \langle X, \Phi \rangle_{\mathfrak{g}} \in \mathcal{P}_{\mathrm{coord}})$
      identifying `LiePoly` with a differential Lie subalgebra of $\mathcal{P}_{\mathrm{coord}} \otimes_{\mathbb{R}} \mathfrak{g}$ -/
  lie_comp : LiePoly →ₗ[ℂ] (Lie →ₗ[ℝ] CoordPoly)
  lie_comp_injective : Function.Injective lie_comp

  /-- Classical adjoint gauge action of $G$ on Lie-algebra-valued polynomials -/
  gauge_action : G → LiePoly →ₗ[ℂ] LiePoly
  gauge_action_one : ∀ X : LiePoly, gauge_action 1 X = X
  gauge_action_mul : ∀ (g h : G) (X : LiePoly),
    gauge_action (g * h) X = gauge_action g (gauge_action h X)

  /-- Ascending $\mathbb{N}$-filtration $\mathcal{F}_d \mathcal{L}$ on `LiePoly` -/
  lieFiltration : ℕ → Submodule ℂ LiePoly
  lieFiltration_mono : Monotone lieFiltration

  /-- Scaling dimension grading on Lie-algebra-valued differential polynomials -/
  classicalDimLie : LiePoly → ℕ
  dimLie_zero : classicalDimLie 0 = 0
  classicalDimLie_smul : ∀ (c : ℂ) (A : LiePoly), c ≠ 0 → classicalDimLie (c • A) = classicalDimLie A
  classicalDimLie_add_le : ∀ A B : LiePoly,
    classicalDimLie (A + B) ≤ max (classicalDimLie A) (classicalDimLie B)

  /-- Exact bidirectional bridge linking `lieFiltration` and `classicalDimLie` -/
  mem_lieFiltration_iff_dim_le : ∀ (d : ℕ) (A : LiePoly), A ∈ lieFiltration d ↔ classicalDimLie A ≤ d
  /-- Sub-additivity of classical scaling dimension under the Lie bracket on `LiePoly` -/
  classicalDimLie_bracket_le : ∀ A B : LiePoly,
    classicalDimLie ⁅A, B⁆ ≤ classicalDimLie A + classicalDimLie B

  /-- Classical Yang–Mills curvature two-form generators $F_{\mu\nu} \in \mathrm{LiePoly}$ of dimension $2$ -/
  F : Fin 4 → Fin 4 → LiePoly
  F_antisymm : ∀ μ ν : Fin 4, F μ ν = - F ν μ
  F_dim : ∀ μ ν : Fin 4, μ ≠ ν → classicalDimLie (F μ ν) = 2

  /-- Non-degeneracy: non-zero curvature for distinct spacetime indices -/
  F_nonzero : ∀ μ ν : Fin 4, μ ≠ ν → F μ ν ≠ 0

  /-- Canonical scalar curvature component $F_{\mu\nu}(X) = \langle X, F_{\mu\nu} \rangle_{\mathfrak{g}} \in \mathcal{P}_{\mathrm{coord}}$ -/
  F_comp : Fin 4 → Fin 4 → Lie →ₗ[ℝ] CoordPoly
  F_comp_def : ∀ (μ ν : Fin 4) (X : Lie), F_comp μ ν X = lie_comp (F μ ν) X
  F_comp_antisymm : ∀ (μ ν : Fin 4) (X : Lie), F_comp μ ν X = - F_comp ν μ X
  F_comp_injective : ∀ (μ ν : Fin 4), μ ≠ ν → Function.Injective (F_comp μ ν)

  /-- Classical spacetime covariant derivative generators $D_\alpha$ of dimension $1$ -/
  covDeriv : Fin 4 → LiePoly →ₗ[ℂ] LiePoly
  covDeriv_dim_le : ∀ (μ : Fin 4) (X : LiePoly), classicalDimLie (covDeriv μ X) ≤ classicalDimLie X + 1
  covDeriv_dim : ∀ (μ : Fin 4) (X : LiePoly), X ≠ 0 → covDeriv μ X ≠ 0 →
    classicalDimLie (covDeriv μ X) = classicalDimLie X + 1
  covDeriv_gauge_equivariant : ∀ (g : G) (μ : Fin 4) (X : LiePoly),
    gauge_action g (covDeriv μ X) = covDeriv μ (gauge_action g X)
  covDeriv_lie_leibniz : ∀ (μ : Fin 4) (A B : LiePoly),
    covDeriv μ ⁅A, B⁆ = ⁅covDeriv μ A, B⁆ + ⁅A, covDeriv μ B⁆
  bianchi_identity_comp : ∀ (l μ ν : Fin 4) (X : Lie),
    lie_comp (covDeriv l (F μ ν) + covDeriv μ (F ν l) + covDeriv ν (F l μ)) X = 0
  bianchi_identity : ∀ (l μ ν : Fin 4),
    covDeriv l (F μ ν) + covDeriv μ (F ν l) + covDeriv ν (F l μ) = 0
  ricci_commutator : ∀ (μ ν : Fin 4) (A : LiePoly),
    covDeriv μ (covDeriv ν A) - covDeriv ν (covDeriv μ A) = ⁅F μ ν, A⁆

  /-- `LiePoly` is generated as a differential Lie algebra over `ℂ` by the curvature `F` and `covDeriv` -/
  LiePoly_generated : ∀ (S : Submodule ℂ LiePoly),
    (∀ (μ ν : Fin 4), F μ ν ∈ S) →
    (∀ (μ : Fin 4) (A : LiePoly), A ∈ S → covDeriv μ A ∈ S) →
    (∀ A B : LiePoly, A ∈ S → B ∈ S → ⁅A, B⁆ ∈ S) →
    S = ⊤

  /-- Gauge-invariant trace pairing contracting two Lie-algebra-valued polynomials into `Poly` -/
  trace_pair : LiePoly → LiePoly → Poly
  trace_pair_add_left : ∀ X1 X2 Y : LiePoly, trace_pair (X1 + X2) Y = trace_pair X1 Y + trace_pair X2 Y
  trace_pair_smul_left : ∀ (c : ℂ) (X Y : LiePoly), trace_pair (c • X) Y = c • trace_pair X Y
  trace_pair_symm : ∀ X Y : LiePoly, trace_pair X Y = trace_pair Y X
  trace_pair_gauge_invariant : ∀ (g : G) (X Y : LiePoly),
    trace_pair (gauge_action g X) (gauge_action g Y) = trace_pair X Y
  trace_pair_ad_invariant : ∀ A X Y : LiePoly,
    trace_pair ⁅A, X⁆ Y + trace_pair X ⁅A, Y⁆ = 0

  /-- Higher-degree gauge-invariant multilinear contraction: contracts any $\mathrm{Ad}(G)$-invariant
      $m$-multilinear form $T : \mathfrak{g}^m \to \mathbb{R}$ (such as the quadratic inner form,
      the symmetric cubic tensor $d_{abc} \propto \mathrm{Im}\mathrm{Tr}(X_a \{X_b, X_c\})$
      producing $\mathrm{Tr}(F_{01}^3)$ in $\mathrm{SU}(N)$ for $N \ge 3$, or higher Casimir/Chevalley
      invariant tensors of $G$) with an $m$-tuple of Lie-algebra-valued curvature polynomials
      $\Phi : \mathrm{Fin}\, m \to \mathrm{LiePoly}$ to produce a gauge-invariant classical observable
      in `Poly` (Jaffe–Witten §4, p. 6). -/
  inv_contract :
    ∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ),
      (∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v) →
      MultilinearMap (RingHom.id ℂ) (fun _ : Fin m => LiePoly) Poly
  inv_contract_gauge_invariant :
    ∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
      (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
      (g : G) (Φ : Fin m → LiePoly),
      inv_contract m T hT (fun k => gauge_action g (Φ k)) = inv_contract m T hT Φ
  inv_contract_ad_invariant :
    ∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
      (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
      (A : LiePoly) (Φ : Fin m → LiePoly),
      ∑ k : Fin m, inv_contract m T hT (Function.update Φ k ⁅A, Φ k⁆) = 0

  /-- Exact classical identification of `F`, `covDeriv`, `⁅·, ·⁆`, `trace_pair`, and `inv_contract`
      with the connection differential-polynomial algebra `CoordPoly` and $(\mathrm{Lie}(G), \mathrm{lie\_inner})$
      (Jaffe–Witten §4, p. 6): There exists a finite `lie_inner`-orthonormal basis `B` of `Lie` such that:
      1. `F μ ν` has coordinate components $\partial_\mu A_\nu - \partial_\nu A_\mu + [A_\mu, A_\nu]$,
      2. `covDeriv μ Φ` has coordinate components $\partial_\mu \Phi + [A_\mu, \Phi]$,
      3. `⁅Φ, Ψ⁆` has coordinate components given by the Lie bracket on `Lie`,
      4. `trace_pair Φ Ψ` is the metric contraction $\sum_{i,j} \langle B_i, B_j \rangle_{\mathfrak{g}} \Phi^{B_i} \Psi^{B_j} = \sum_i \Phi^{B_i} \Psi^{B_i}$, and
      5. `inv_contract m T hT Φ` is the multilinear invariant tensor contraction
         $\sum_{i_1, \dots, i_m} T(B_{i_1}, \dots, B_{i_m}) \prod_{k=1}^m \Phi_k^{B_{i_k}}$. -/
  F_and_trace_from_Lie : ∃ (d : ℕ) (B : Fin d → Lie),
    0 < d ∧
    (∀ i j : Fin d, lie_inner (B i) (B j) = if i = j then 1 else 0) ∧
    (∀ X : Lie, X = ∑ i : Fin d, lie_inner X (B i) • B i) ∧
    (∀ (μ ν : Fin 4) (X : Lie),
      F_comp μ ν X =
        coordDeriv μ (A_coord ν X) - coordDeriv ν (A_coord μ X) +
        ∑ i : Fin d, ∑ j : Fin d,
          ((lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) • (A_coord μ (B i) * A_coord ν (B j))) ∧
    (∀ (μ : Fin 4) (Φ : LiePoly) (X : Lie),
      lie_comp (covDeriv μ Φ) X =
        coordDeriv μ (lie_comp Φ X) +
        ∑ i : Fin d, ∑ j : Fin d,
          ((lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) • (A_coord μ (B i) * lie_comp Φ (B j))) ∧
    (∀ (Φ Ψ : LiePoly) (X : Lie),
      lie_comp ⁅Φ, Ψ⁆ X =
        ∑ i : Fin d, ∑ j : Fin d,
          ((lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) • (lie_comp Φ (B i) * lie_comp Ψ (B j))) ∧
    (∀ (Φ Ψ : LiePoly),
      poly_to_coord (trace_pair Φ Ψ) =
        ∑ i : Fin d, ∑ j : Fin d,
          ((lie_inner (B i) (B j) : ℝ) : ℂ) • (lie_comp Φ (B i) * lie_comp Ψ (B j))) ∧
    (∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
       (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
       (Φ : Fin m → LiePoly),
      poly_to_coord (inv_contract m T hT Φ) =
        ∑ idx : Fin m → Fin d,
          ((T (fun k => B (idx k)) : ℝ) : ℂ) • ∏ k : Fin m, lie_comp (Φ k) (B (idx k)))
  trace_pair_dim_le : ∀ X Y : LiePoly,
    classicalDim (trace_pair X Y) ≤ classicalDimLie X + classicalDimLie Y
  trace_pair_F_dim : ∀ μ ν : Fin 4, μ ≠ ν →
    classicalDim (trace_pair (F μ ν) (F μ ν)) = 4
  inv_contract_dim_le :
    ∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
      (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
      (Φ : Fin m → LiePoly),
      classicalDim (inv_contract m T hT Φ) ≤ ∑ k : Fin m, classicalDimLie (Φ k)
  inv_contract_F_dim :
    ∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
      (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
      (μ ν : Fin m → Fin 4),
      (∀ k : Fin m, μ k ≠ ν k) →
      inv_contract m T hT (fun k => F (μ k) (ν k)) ≠ 0 →
      classicalDim (inv_contract m T hT (fun k => F (μ k) (ν k))) = 2 * m
  /-- The invariant observable algebra `Poly` is generated as a `ℂ`-algebra by the quadratic
      trace pairings `trace_pair` and the higher $\mathrm{Ad}(G)$-invariant multilinear
      contractions `inv_contract` -/
  Poly_generated_by_inv_contract : ∀ (S : Submodule ℂ Poly),
    (1 ∈ S) →
    (∀ X Y : LiePoly, trace_pair X Y ∈ S) →
    (∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
       (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
       (Φ : Fin m → LiePoly),
       inv_contract m T hT Φ ∈ S) →
    (∀ P Q : Poly, P ∈ S → Q ∈ S → P * Q ∈ S) →
    S = ⊤

  /-- Tensorial representation action of spacetime transformations on `LiePoly` -/
  transformLie : Matrix (Fin 4) (Fin 4) ℝ → LiePoly →ₗ[ℂ] LiePoly
  transformLie_id : transformLie 1 = LinearMap.id
  transformLie_mul : ∀ (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ),
    R1.transpose * minkowskiMetric * R1 = minkowskiMetric →
    R2.transpose * minkowskiMetric * R2 = minkowskiMetric →
    transformLie (R1 * R2) = (transformLie R1).comp (transformLie R2)
  transformLie_F : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4),
    R.transpose * minkowskiMetric * R = minkowskiMetric →
    transformLie R (F μ ν) =
      ∑ μ' : Fin 4, ∑ ν' : Fin 4, ((R μ' μ * R ν' ν : ℝ) : ℂ) • F μ' ν'
  transformLie_covDeriv : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (Φ : LiePoly),
    R.transpose * minkowskiMetric * R = minkowskiMetric →
    transformLie R (covDeriv μ Φ) =
      ∑ μ' : Fin 4, ((R μ' μ : ℝ) : ℂ) • covDeriv μ' (transformLie R Φ)
  transformLie_bracket : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ Ψ : LiePoly),
    transformLie R ⁅Φ, Ψ⁆ = ⁅transformLie R Φ, transformLie R Ψ⁆

  /-- Euclidean $\mathrm{SO}(4)$ action on `LiePoly` defined via the complexified Wick rotation
      $\tilde{R} = W R W^{-1}$ ($W = \mathrm{diag}(i, 1, 1, 1)$), agreeing with `transformLie_F`
      and `transformLie_covDeriv` on the overlap $\mathrm{SO}(3) = \mathrm{SO}(4) \cap \mathrm{SO}^+(1,3)$
      and preserving the quadratic scalar `tr_F_sq`. -/
  transformLie_euclid_mul : ∀ (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ),
    R1.transpose * R1 = 1 → R2.transpose * R2 = 1 →
    transformLie (R1 * R2) = (transformLie R1).comp (transformLie R2)
  transformLie_euclid_F : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (μ ν : Fin 4),
    R.transpose * R = 1 → Matrix.det R = 1 →
    transformLie R (F μ ν) =
      ∑ μ' : Fin 4, ∑ ν' : Fin 4,
        (wickRotateMatrix R μ' μ * wickRotateMatrix R ν' ν) • F μ' ν'
  transformLie_euclid_covDeriv : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (μ : Fin 4) (Φ : LiePoly),
    R.transpose * R = 1 → Matrix.det R = 1 →
    transformLie R (covDeriv μ Φ) =
      ∑ μ' : Fin 4, (wickRotateMatrix R μ' μ) • covDeriv μ' (transformLie R Φ)

  /-- Lorentz representation action of $\mathrm{SO}^+(1,3)$ and Wick-rotated Euclidean $\mathrm{SO}(4)$ on local polynomials -/
  transform : Matrix (Fin 4) (Fin 4) ℝ → Poly →ₗ[ℂ] Poly
  transform_id : transform 1 = LinearMap.id
  transform_mul : ∀ (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ),
    R1.transpose * minkowskiMetric * R1 = minkowskiMetric →
    R2.transpose * minkowskiMetric * R2 = minkowskiMetric →
    transform (R1 * R2) = (transform R1).comp (transform R2)
  transform_euclid_mul : ∀ (R1 R2 : Matrix (Fin 4) (Fin 4) ℝ),
    R1.transpose * R1 = 1 → R2.transpose * R2 = 1 →
    transform (R1 * R2) = (transform R1).comp (transform R2)
  transform_one : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ), transform R 1 = 1
  transform_prod : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (P Q : Poly),
    transform R (P * Q) = transform R P * transform R Q
  transform_trace_pair : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (Φ Ψ : LiePoly),
    transform R (trace_pair Φ Ψ) = trace_pair (transformLie R Φ) (transformLie R Ψ)
  transform_inv_contract :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
      (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
      (Φ : Fin m → LiePoly),
      transform R (inv_contract m T hT Φ) = inv_contract m T hT (fun k => transformLie R (Φ k))
  transform_dim : ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (P : Poly),
    classicalDim (transform R P) ≤ classicalDim P
  conj_inv_contract_F :
    ∀ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Lie) ℝ)
      (hT : ∀ (g : G) (v : Fin m → Lie), T (fun k => adjoint_action g (v k)) = T v)
      (μ ν : Fin m → Fin 4),
      conj (inv_contract m T hT (fun k => F (μ k) (ν k))) =
        inv_contract m T hT (fun k => F (μ k) (ν k))
  /-- Compatibility of Hermitian conjugation with the Wick-rotated Euclidean $\mathrm{SO}(4)$ action:
      since $\overline{W R W^{-1}} = W (\theta R \theta) W^{-1}$, conjugation intertwines
      `transform R` with `transform (θ R θ)` (required for OS reflection positivity of rotations
      and Klein–Landau analytic continuation). -/
  conj_transform_euclid :
    ∀ (R : Matrix (Fin 4) (Fin 4) ℝ) (P : Poly),
      R.transpose * R = 1 → Matrix.det R = 1 →
      conj (transform R P) = transform (timeReflectMatrix * R * timeReflectMatrix) (conj P)

  /-- Distinguished scalar Lagrangian density $\mathrm{Tr}(F_{\mu\nu} F^{\mu\nu})$ of scaling dimension $4$ -/
  tr_F_sq : Poly
  tr_F_sq_nonzero : tr_F_sq ≠ 0
  tr_F_sq_dim : classicalDim tr_F_sq = 4
  tr_F_sq_self_conj : conj tr_F_sq = tr_F_sq
  tr_F_sq_def : tr_F_sq =
    ∑ μ : Fin 4, ∑ ν : Fin 4,
      ((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ) • trace_pair (F μ ν) (F μ ν)

  /-- Distinguished symmetric **classical** stress-energy tensor $T_{\mu\nu}^{\mathrm{cl}}$ of scaling dimension $4$.
      Its algebraic trace $\sum_\mu \eta^{\mu\mu} T_{\mu\mu}^{\mathrm{cl}} = 0$ vanishes classically; the
      **quantum** renormalized stress-energy tensor is specified separately on `WightmanQuantumYangMills`
      (`stress_energy_field` / `stress_energy_form`) so the quantum trace anomaly is not forbidden. -/
  stress_energy : Fin 4 → Fin 4 → Poly
  stress_energy_symm : ∀ μ ν : Fin 4, stress_energy μ ν = stress_energy ν μ
  stress_energy_dim : ∀ μ ν : Fin 4, classicalDim (stress_energy μ ν) = 4
  stress_energy_00_nonzero : stress_energy 0 0 ≠ 0
  stress_energy_self_conj : ∀ μ ν : Fin 4, conj (stress_energy μ ν) = stress_energy μ ν
  stress_energy_def : ∀ μ ν : Fin 4,
    stress_energy μ ν =
      ∑ α : Fin 4, ((-minkowskiMetric α α : ℝ) : ℂ) • trace_pair (F μ α) (F ν α) +
        ((minkowskiMetric μ ν / 4 : ℝ) : ℂ) • tr_F_sq

  /-- Number of gluon degrees of freedom $\dim_{\mathbb{R}}(\mathfrak{g})$ -/
  dim_gauge : ℕ := Module.finrank ℝ Lie
  /-- Locks `dim_gauge` strictly to $\dim_{\mathbb{R}}(\mathfrak{g})$ (default value alone generates no proof obligation). -/
  dim_gauge_eq : dim_gauge = Module.finrank ℝ Lie

  /-- Leading perturbative UV normalization constant $c_P > 0$ -/
  uv_two_point_coeff : Poly → ℝ
  uv_two_point_coeff_pos : ∀ P : Poly, P ≠ 0 → 0 < uv_two_point_coeff P
  /-- Perturbative identification: The leading short-distance two-point coefficient of $\mathrm{Tr}(F^2)$
      is strictly proportional to the number of gluons $\dim_{\mathbb{R}}(\mathfrak{g})$.
      Here $\mathcal{O}_{\mathrm{Tr}(F^2)}$ is normalized as $4 T^\mu_\mu$ (matching the free-field
      $\langle (F_{\mu\nu}^a)^2(x)(F_{\rho\sigma}^b)^2(0)\rangle_c = 48 d_G / (\pi^4 \|x\|^8)$
      normalization rather than $T^\mu_\mu$'s $3 d_G / \pi^4$). -/
  uv_two_point_tr_F_sq_eq : uv_two_point_coeff tr_F_sq = 48 * (dim_gauge : ℝ) / (Real.pi ^ 4)

  /-- One-loop **two-point** logarithmic asymptotic-freedom exponent $\gamma_P = \gamma_P^{(0)} / b_0$
      appearing as $(-\log \lambda)^{-\gamma_P}$ in short-distance 2-point functions
      $\langle \mathcal{O}_{P^*}(\lambda x) \mathcal{O}_P(0) \rangle_c \sim c_P \lambda^{-2d} (-\log \lambda)^{-\gamma_P}$. -/
  anomalous_exponent : Poly → ℝ
  /-- Asymptotic-freedom RG suppression for the renormalized scalar gluonium operator $\mathrm{Tr}(F^2)$:
      since $T^\mu_\mu = \frac{\beta(g)}{2g} [F^2_{\mathrm{can}}]_R$ is RG-invariant and
      $\frac{\beta(g(\mu))}{2g(\mu)} \sim -\frac{1}{4 \log(\mu/\Lambda)}$, the two-point correlator
      scales as $|x|^{-8} (-\log |x|)^{-2}$, giving the two-point logarithmic exponent $\gamma(F^2) = 2$.
      (Normalizing $\mathcal{O}_{\mathrm{Tr}(F^2)} = 4 T^\mu_\mu$ absorbs the factor $1/16 = (-1/4)^2$
      so the prefactor in `uv_two_point_tr_F_sq_eq` is $48 d_G / \pi^4$.) -/
  anomalous_tr_F_sq : anomalous_exponent tr_F_sq = 2
  /-- Classical non-renormalization exponent notation for the classical conserved stress-energy tensor
      polynomial `stress_energy μ ν` ($\gamma = 0$). -/
  anomalous_stress_energy : ∀ μ ν : Fin 4, anomalous_exponent (stress_energy μ ν) = 0

  /-- Perturbative Operator Product Expansion (OPE) short-distance Wilson coefficient
      $C_{P, Q}^R(z)$ for $\mathcal{O}_P(x) \mathcal{O}_Q(y) \sim \sum_R C_{P, Q}^R(x - y) \mathcal{O}_R(y)$ -/
  ope_coeff : Poly → Poly → Poly → EuclideanSpace4 → ℂ
  /-- Asymptotic-freedom scaling bound for OPE Wilson coefficients permitting logarithmic RG running:
      for every $\varepsilon > 0$ and $z \neq 0$, there exist $C \ge 0$ and $\delta > 0$ such that
      $\|C_{P, Q}^R(\lambda z)\| \le C \lambda^{\dim R - \dim P - \dim Q - \varepsilon}$ for all
      $0 < \lambda \le \delta$. Unlike strict classical homogeneity, this permits arbitrary
      $(-\log \lambda)^{\alpha}$ factors generated by perturbative renormalization. -/
  ope_coeff_scaling : ∀ (P Q R : Poly) (z : EuclideanSpace4),
    z ≠ 0 →
    ∀ ε : ℝ, 0 < ε →
      ∃ (C δ : ℝ), 0 ≤ C ∧ 0 < δ ∧
        ∀ scale : ℝ, 0 < scale → scale ≤ δ →
          ‖ope_coeff P Q R (scale • z)‖ ≤
            C * scale ^ (((classicalDim R : ℝ) - (classicalDim P : ℝ) - (classicalDim Q : ℝ)) - ε)

attribute [instance] CurvaturePolynomialAlgebra.commRing
attribute [instance] CurvaturePolynomialAlgebra.algebra
attribute [instance] CurvaturePolynomialAlgebra.nontrivial
attribute [instance] CurvaturePolynomialAlgebra.commRingCoord
attribute [instance] CurvaturePolynomialAlgebra.algebraCoord
attribute [instance] CurvaturePolynomialAlgebra.addCommGroupLie
attribute [instance] CurvaturePolynomialAlgebra.moduleLie
attribute [instance] CurvaturePolynomialAlgebra.bracketLiePoly
attribute [instance] CurvaturePolynomialAlgebra.lieRingLie
attribute [instance] CurvaturePolynomialAlgebra.lieAlgebraLie
attribute [instance] CurvaturePolynomialAlgebra.finDimLie
attribute [instance] CurvaturePolynomialAlgebra.topologicalSpaceLie
attribute [instance] CurvaturePolynomialAlgebra.t2SpaceLie
attribute [instance] CurvaturePolynomialAlgebra.topologicalAddGroupLie
attribute [instance] CurvaturePolynomialAlgebra.continuousSMulLie

/-- Wick-rotated $\mathrm{SO}(4)$ matrices satisfy $\tilde{R} \eta_{\mathbb{C}} \tilde{R}^T = \eta_{\mathbb{C}}$. -/
@[category API, AMS 15]
theorem wickRotateMatrix_minkowski_ortho (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.transpose * R = 1) :
    wickRotateMatrix R * minkowskiMetric.map Complex.ofReal * (wickRotateMatrix R).transpose =
      minkowskiMetric.map Complex.ofReal := by
  have hη_sq : minkowskiMetric.map Complex.ofReal * minkowskiMetric.map Complex.ofReal =
      (1 : Matrix (Fin 4) (Fin 4) ℂ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [minkowskiMetric, vec4, ofCoords, toCoords, Matrix.mul_apply, Matrix.diagonal_apply]
  have hleft :
      (minkowskiMetric.map Complex.ofReal * (wickRotateMatrix R).transpose *
        minkowskiMetric.map Complex.ofReal) * wickRotateMatrix R = 1 := by
    calc (minkowskiMetric.map Complex.ofReal * (wickRotateMatrix R).transpose *
            minkowskiMetric.map Complex.ofReal) * wickRotateMatrix R
        = minkowskiMetric.map Complex.ofReal *
            ((wickRotateMatrix R).transpose * minkowskiMetric.map Complex.ofReal *
              wickRotateMatrix R) := by simp [Matrix.mul_assoc]
      _ = minkowskiMetric.map Complex.ofReal * minkowskiMetric.map Complex.ofReal := by
            rw [wickRotateMatrix_preserves_minkowski R hR]
      _ = 1 := hη_sq
  have hright :
      wickRotateMatrix R *
        (minkowskiMetric.map Complex.ofReal * (wickRotateMatrix R).transpose *
          minkowskiMetric.map Complex.ofReal) = 1 :=
    mul_eq_one_comm.mp hleft
  calc wickRotateMatrix R * minkowskiMetric.map Complex.ofReal * (wickRotateMatrix R).transpose
      = (wickRotateMatrix R *
          (minkowskiMetric.map Complex.ofReal * (wickRotateMatrix R).transpose *
            minkowskiMetric.map Complex.ofReal)) * minkowskiMetric.map Complex.ofReal := by
          simp [Matrix.mul_assoc, hη_sq]
    _ = minkowskiMetric.map Complex.ofReal := by rw [hright, one_mul]

/-- The Wick-rotated Euclidean $\mathrm{SO}(4)$ action preserves the scalar Lagrangian density
    $\mathrm{Tr}(F_{\mu\nu} F^{\mu\nu})$ identically. -/
@[category API, AMS 81]
theorem CurvaturePolynomialAlgebra.transform_euclid_tr_F_sq
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G)
    (R : Matrix (Fin 4) (Fin 4) ℝ)
    (hR : R.transpose * R = 1) (hdet : Matrix.det R = 1) :
    Curv.transform R Curv.tr_F_sq = Curv.tr_F_sq := by
  let Rw := wickRotateMatrix R
  let η : Fin 4 → ℂ := fun μ => ((minkowskiMetric μ μ : ℝ) : ℂ)
  have h_ortho : ∀ μ' μ'' : Fin 4,
      ∑ μ : Fin 4, η μ * Rw μ' μ * Rw μ'' μ = if μ' = μ'' then η μ' else 0 := by
    intro μ' μ''
    have hM := congrFun (congrFun (wickRotateMatrix_minkowski_ortho R hR) μ') μ''
    have h_lhs :
        (Rw * minkowskiMetric.map Complex.ofReal * Rw.transpose) μ' μ'' =
          ∑ μ : Fin 4, η μ * Rw μ' μ * Rw μ'' μ := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.map_apply,
        minkowskiMetric, Matrix.diagonal_apply, η]
      refine Finset.sum_congr rfl fun μ _ => ?_
      have h_inner :
          ∑ x : Fin 4,
              Rw μ' x * ((if x = μ then toCoords (vec4 1 (-1) (-1) (-1)) x else 0 : ℝ) : ℂ) =
            Rw μ' μ * ((toCoords (vec4 1 (-1) (-1) (-1)) μ : ℝ) : ℂ) := by
        rw [Finset.sum_eq_single μ]
        · simp
        · intro x _ hx; simp [hx]
        · intro h; exact absurd (Finset.mem_univ μ) h
      rw [h_inner]
      simp only [ite_true]
      ring
    have h_rhs :
        (minkowskiMetric.map Complex.ofReal) μ' μ'' = if μ' = μ'' then η μ' else 0 := by
      by_cases h : μ' = μ''
      · subst h; simp [minkowskiMetric, η]
      · simp [minkowskiMetric, h]
    exact h_lhs.symm.trans (hM.trans h_rhs)
  have h_tp_sum_left : ∀ (s : Finset (Fin 4)) (f : Fin 4 → Curv.LiePoly) (Y : Curv.LiePoly),
      Curv.trace_pair (∑ i ∈ s, f i) Y = ∑ i ∈ s, Curv.trace_pair (f i) Y := by
    intro s f Y
    induction s using Finset.induction_on with
    | empty =>
        have h0 : Curv.trace_pair 0 Y = 0 := by
          have := Curv.trace_pair_smul_left 0 0 Y
          simpa using this
        simpa using h0
    | insert a s ha ih =>
        rw [Finset.sum_insert ha, Curv.trace_pair_add_left, ih, Finset.sum_insert ha]
  have h_tp_sum_right : ∀ (s : Finset (Fin 4)) (X : Curv.LiePoly) (f : Fin 4 → Curv.LiePoly),
      Curv.trace_pair X (∑ i ∈ s, f i) = ∑ i ∈ s, Curv.trace_pair X (f i) := by
    intro s X f
    rw [Curv.trace_pair_symm X (∑ i ∈ s, f i), h_tp_sum_left]
    exact Finset.sum_congr rfl fun i _ => Curv.trace_pair_symm (f i) X
  have h_tp_smul_right : ∀ (c : ℂ) (X Y : Curv.LiePoly),
      Curv.trace_pair X (c • Y) = c • Curv.trace_pair X Y := by
    intro c X Y
    rw [Curv.trace_pair_symm, Curv.trace_pair_smul_left, Curv.trace_pair_symm]
  have h_cast : ∀ μ ν : Fin 4,
      ((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ) = η μ * η ν := by
    intro μ ν; push_cast; rfl
  have h_expand :
      ∀ μ ν : Fin 4,
        (η μ * η ν) •
          Curv.trace_pair
            (∑ μ' : Fin 4, ∑ ν' : Fin 4, (Rw μ' μ * Rw ν' ν) • Curv.F μ' ν')
            (∑ μ'' : Fin 4, ∑ ν'' : Fin 4, (Rw μ'' μ * Rw ν'' ν) • Curv.F μ'' ν'') =
        ∑ μ' : Fin 4, ∑ ν' : Fin 4, ∑ μ'' : Fin 4, ∑ ν'' : Fin 4,
          ((η μ * Rw μ' μ * Rw μ'' μ) * (η ν * Rw ν' ν * Rw ν'' ν)) •
            Curv.trace_pair (Curv.F μ' ν') (Curv.F μ'' ν'') := by
    intro μ ν
    rw [h_tp_sum_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ' _ => ?_
    rw [h_tp_sum_left, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν' _ => ?_
    rw [h_tp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun μ'' _ => ?_
    rw [h_tp_sum_right, Finset.smul_sum]
    refine Finset.sum_congr rfl fun ν'' _ => ?_
    rw [Curv.trace_pair_smul_left, h_tp_smul_right, smul_smul, smul_smul]
    congr 1; ring
  conv_lhs => rw [Curv.tr_F_sq_def]
  simp_rw [map_sum, map_smul, Curv.transform_trace_pair,
    Curv.transformLie_euclid_F R _ _ hR hdet, h_cast]
  have h_eq : ∀ μ ν : Fin 4,
      (η μ * η ν) •
        Curv.trace_pair
          (∑ μ' : Fin 4, ∑ ν' : Fin 4, (wickRotateMatrix R μ' μ * wickRotateMatrix R ν' ν) • Curv.F μ' ν')
          (∑ μ'' : Fin 4, ∑ ν'' : Fin 4, (wickRotateMatrix R μ'' μ * wickRotateMatrix R ν'' ν) • Curv.F μ'' ν'') =
      ∑ μ' : Fin 4, ∑ ν' : Fin 4, ∑ μ'' : Fin 4, ∑ ν'' : Fin 4,
        ((η μ * Rw μ' μ * Rw μ'' μ) * (η ν * Rw ν' ν * Rw ν'' ν)) •
          Curv.trace_pair (Curv.F μ' ν') (Curv.F μ'' ν'') := h_expand
  simp_rw [h_eq]
  have h_pull : ∀ (f : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Curv.Poly),
      ∑ μ : Fin 4, ∑ ν : Fin 4, ∑ μ' : Fin 4, ∑ ν' : Fin 4, ∑ μ'' : Fin 4, ∑ ν'' : Fin 4,
          f μ ν μ' ν' μ'' ν'' =
        ∑ μ' : Fin 4, ∑ ν' : Fin 4, ∑ μ'' : Fin 4, ∑ ν'' : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          f μ ν μ' ν' μ'' ν'' := by
    intro f
    have h1 : ∀ (g : Fin 4 → Fin 4 → Fin 4 → Fin 4 → Fin 4 → Curv.Poly),
        ∑ ν, ∑ μ', ∑ ν', ∑ μ'', ∑ ν'', g ν μ' ν' μ'' ν'' =
          ∑ μ', ∑ ν', ∑ μ'', ∑ ν'', ∑ ν, g ν μ' ν' μ'' ν'' := by
      intro g
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun ν' _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun μ'' _ => Finset.sum_comm
    calc ∑ μ, ∑ ν, ∑ μ', ∑ ν', ∑ μ'', ∑ ν'', f μ ν μ' ν' μ'' ν''
        = ∑ μ, ∑ μ', ∑ ν', ∑ μ'', ∑ ν'', ∑ ν, f μ ν μ' ν' μ'' ν'' := by
            exact Finset.sum_congr rfl fun μ _ => h1 (f μ)
      _ = ∑ μ', ∑ ν', ∑ μ'', ∑ ν'', ∑ μ, ∑ ν, f μ ν μ' ν' μ'' ν'' := by
            exact h1 (fun μ μ' ν' μ'' ν'' => ∑ ν, f μ ν μ' ν' μ'' ν'')
  rw [h_pull]
  calc ∑ μ' : Fin 4, ∑ ν' : Fin 4, ∑ μ'' : Fin 4, ∑ ν'' : Fin 4, ∑ μ : Fin 4, ∑ ν : Fin 4,
          ((η μ * Rw μ' μ * Rw μ'' μ) * (η ν * Rw ν' ν * Rw ν'' ν)) •
            Curv.trace_pair (Curv.F μ' ν') (Curv.F μ'' ν'')
      = ∑ μ' : Fin 4, ∑ ν' : Fin 4, ∑ μ'' : Fin 4, ∑ ν'' : Fin 4,
          ((∑ μ : Fin 4, η μ * Rw μ' μ * Rw μ'' μ) *
           (∑ ν : Fin 4, η ν * Rw ν' ν * Rw ν'' ν)) •
            Curv.trace_pair (Curv.F μ' ν') (Curv.F μ'' ν'') := by
        refine Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun ν' _ =>
          Finset.sum_congr rfl fun μ'' _ => Finset.sum_congr rfl fun ν'' _ => ?_
        simp_rw [Finset.sum_mul, Finset.mul_sum, Finset.sum_smul]
    _ = ∑ μ' : Fin 4, ∑ ν' : Fin 4, ∑ μ'' : Fin 4, ∑ ν'' : Fin 4,
          ((if μ' = μ'' then η μ' else 0) * (if ν' = ν'' then η ν' else 0)) •
            Curv.trace_pair (Curv.F μ' ν') (Curv.F μ'' ν'') := by
        simp_rw [h_ortho]
    _ = ∑ μ' : Fin 4, ∑ ν' : Fin 4,
          (η μ' * η ν') • Curv.trace_pair (Curv.F μ' ν') (Curv.F μ' ν') := by
        refine Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun ν' _ => ?_
        simp [mul_ite, ite_mul, zero_mul, mul_zero]
    _ = Curv.tr_F_sq := by
        rw [Curv.tr_F_sq_def]
        refine Finset.sum_congr rfl fun μ' _ => Finset.sum_congr rfl fun ν' _ => ?_
        rw [h_cast]

/-- Classical Yang–Mills equation-of-motion current
    $\mathcal{E}_\nu = D^\mu F_{\mu\nu} = \sum_\mu \eta^{\mu\mu} D_\mu F_{\mu\nu} \in \mathrm{LiePoly}$
    (Jaffe–Witten §4, p. 6). Under Wick rotation $W = \mathrm{diag}(i, 1, 1, 1)$, this spans the
    same complex ideal as the Euclidean Yang–Mills equations of motion. -/
def CurvaturePolynomialAlgebra.eomVector
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) (ν : Fin 4) : Curv.LiePoly :=
  ∑ μ : Fin 4, ((minkowskiMetric μ μ : ℝ) : ℂ) • Curv.covDeriv μ (Curv.F μ ν)

/-- Membership in the differential Lie ideal of `Curv.LiePoly` generated by the classical
    Yang–Mills equations of motion $\mathcal{E}_\nu = D^\mu F_{\mu\nu}$ under $\mathbb{C}$-linear
    combinations, covariant derivatives $D_\alpha$, and Lie brackets `⁅A, ·⁆` / `⁅·, B⁆`. -/
inductive CurvaturePolynomialAlgebra.InLieEom
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) : Curv.LiePoly → Prop
  | eom (ν : Fin 4) : InLieEom Curv (Curv.eomVector ν)
  | zero : InLieEom Curv 0
  | add {X Y : Curv.LiePoly} : InLieEom Curv X → InLieEom Curv Y → InLieEom Curv (X + Y)
  | smul (c : ℂ) {X : Curv.LiePoly} : InLieEom Curv X → InLieEom Curv (c • X)
  | covDeriv (μ : Fin 4) {X : Curv.LiePoly} : InLieEom Curv X → InLieEom Curv (Curv.covDeriv μ X)
  | bracket_left (A : Curv.LiePoly) {X : Curv.LiePoly} :
      InLieEom Curv X → InLieEom Curv ⁅A, X⁆
  | bracket_right {X : Curv.LiePoly} (B : Curv.LiePoly) :
      InLieEom Curv X → InLieEom Curv ⁅X, B⁆

/-- The classical Yang–Mills equations-of-motion ideal $\mathcal{I}_{\mathrm{EOM}} \subset \mathrm{Poly}$:
    the ideal generated by all gauge-invariant contractions (`trace_pair` and `inv_contract`)
    containing at least one factor in `InLieEom Curv` (vanishing on solutions of
    $D^\mu F_{\mu\nu} = 0$, Jaffe–Witten §4, p. 6). -/
def CurvaturePolynomialAlgebra.eomIdeal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) : Ideal Curv.Poly :=
  Ideal.span
    ({ P : Curv.Poly | ∃ X Y : Curv.LiePoly, Curv.InLieEom X ∧ P = Curv.trace_pair X Y } ∪
     { P : Curv.Poly |
       ∃ (m : ℕ) (T : MultilinearMap (RingHom.id ℝ) (fun _ : Fin m => Curv.Lie) ℝ)
         (hT : ∀ (g : G) (v : Fin m → Curv.Lie), T (fun k => Curv.adjoint_action g (v k)) = T v)
         (Φ : Fin m → Curv.LiePoly) (k : Fin m),
         Curv.InLieEom (Φ k) ∧ P = Curv.inv_contract m T hT Φ })

/-- Non-degeneracy of the on-shell quotient $\mathrm{Poly} / \mathcal{I}_{\mathrm{EOM}}$:
    the scalar Lagrangian density $\mathrm{Tr}(F_{\mu\nu} F^{\mu\nu})$ does not belong to the
    classical equations-of-motion ideal `Curv.eomIdeal` (proved via an explicit constant-curvature
    abelian on-shell jet). -/
@[category API, AMS 81]
theorem CurvaturePolynomialAlgebra.tr_F_sq_not_mem_eomIdeal
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) :
    Curv.tr_F_sq ∉ Curv.eomIdeal := by
  classical
  rcases Curv.F_and_trace_from_Lie with
    ⟨d, B, hd, hB_ortho, _hB_span, hF_comp, hcov, hbrack, htp, hinv⟩
  let i0 : Fin d := ⟨0, hd⟩
  let jet : List (Fin 4) → Fin 4 → (Curv.Lie →ₗ[ℝ] ℂ) :=
    fun α ν =>
      if α = [1] ∧ ν = 2 then
        { toFun := fun X => ((Curv.lie_inner X (B i0) : ℝ) : ℂ)
          map_add' := fun X Y => by simp
          map_smul' := fun r X => by simp }
      else 0
  have hjet_perm : ∀ (α β : List (Fin 4)), α.Perm β → jet α = jet β := by
    intro α β hperm
    funext ν
    have hiff : α = [1] ↔ β = [1] := by
      constructor
      · intro h; subst h; exact hperm.symm.eq_singleton
      · intro h; subst h; exact hperm.eq_singleton
    simp only [jet, hiff]
  rcases Curv.coord_jet_universal jet hjet_perm with ⟨ev, _hev_alg, hev_jet⟩
  let JetVan : Curv.CoordPoly → Prop :=
    fun f => ∀ L : List (Fin 4), ev (L.foldr (fun μ P => Curv.coordDeriv μ P) f) = 0
  have hJet_zero : JetVan 0 := by
    have h0 : ∀ L : List (Fin 4), L.foldr (fun α P => Curv.coordDeriv α P) 0 = 0 := by
      intro L
      induction L with
      | nil => rfl
      | cons a t ih => simp [ih]
    intro L
    rw [h0 L, map_zero]
  have hfoldr_add : ∀ (L : List (Fin 4)) (f g : Curv.CoordPoly),
      L.foldr (fun μ P => Curv.coordDeriv μ P) (f + g) =
        L.foldr (fun μ P => Curv.coordDeriv μ P) f +
        L.foldr (fun μ P => Curv.coordDeriv μ P) g := by
    intro L f g
    induction L with
    | nil => rfl
    | cons μ rest ih => simp [ih]
  have hfoldr_smul : ∀ (L : List (Fin 4)) (c : ℂ) (f : Curv.CoordPoly),
      L.foldr (fun μ P => Curv.coordDeriv μ P) (c • f) =
        c • L.foldr (fun μ P => Curv.coordDeriv μ P) f := by
    intro L c f
    induction L with
    | nil => rfl
    | cons μ rest ih => simp [ih]
  have hJet_add : ∀ {f g}, JetVan f → JetVan g → JetVan (f + g) := by
    intro f g hf hg L
    rw [hfoldr_add, map_add, hf L, hg L, add_zero]
  have hJet_smul : ∀ (c : ℂ) {f}, JetVan f → JetVan (c • f) := by
    intro c f hf L
    rw [hfoldr_smul, Algebra.smul_def, map_mul, hf L, mul_zero]
  have hJet_sum : ∀ {ι : Type} (s : Finset ι) (f : ι → Curv.CoordPoly),
      (∀ i ∈ s, JetVan (f i)) → JetVan (∑ i ∈ s, f i) := by
    intro ι s f hf
    induction s using Finset.induction_on with
    | empty => simpa using hJet_zero
    | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        exact hJet_add (hf a (Finset.mem_insert_self a s))
          (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))
  have hJet_deriv : ∀ (μ : Fin 4) {f}, JetVan f → JetVan (Curv.coordDeriv μ f) := by
    intro μ f hf L
    have := hf (L ++ [μ])
    simpa [List.foldr_append] using this
  have hJet_mul_right : ∀ (g : Curv.CoordPoly) {f}, JetVan f → JetVan (g * f) := by
    intro g f hf L
    induction L using List.reverseRecOn generalizing g f with
    | nil =>
        have h0 : ev f = 0 := hf []
        rw [List.foldr_nil, map_mul, h0, mul_zero]
    | append_singleton xs a ihxs =>
        rw [List.foldr_append]
        change ev (xs.foldr (fun α P => Curv.coordDeriv α P) (Curv.coordDeriv a (g * f))) = 0
        rw [Curv.coordDeriv_leibniz, hfoldr_add, map_add]
        have h1 := ihxs (Curv.coordDeriv a g) hf
        have h2 := ihxs g (hJet_deriv a hf)
        rw [h1, h2, add_zero]
  have hJet_mul_left : ∀ {f} (g : Curv.CoordPoly), JetVan f → JetVan (f * g) := by
    intro f g hf
    rw [mul_comm]
    exact hJet_mul_right g hf
  have hA_van : ∀ (ν : Fin 4) (i : Fin d), i ≠ i0 → JetVan (Curv.A_coord ν (B i)) := by
    intro ν i hi L
    rw [hev_jet L ν (B i)]
    simp only [jet]
    split_ifs with h
    · simp [hB_ortho i i0, hi]
    · simp
  have hF_deriv_van : ∀ (α μ ν : Fin 4) (X : Curv.Lie),
      JetVan (Curv.coordDeriv α (Curv.F_comp μ ν X)) := by
    intro α μ ν X
    rw [hF_comp μ ν X]
    have hlin1 : JetVan (Curv.coordDeriv α (Curv.coordDeriv μ (Curv.A_coord ν X))) := by
      intro L
      have := hev_jet (L ++ [α, μ]) ν X
      have hne : L ++ [α, μ] ≠ [1] := by
        intro hlen
        have := congrArg List.length hlen
        simp at this
      simpa [List.foldr_append, jet, hne] using this
    have hlin2 : JetVan (Curv.coordDeriv α (Curv.coordDeriv ν (Curv.A_coord μ X))) := by
      intro L
      have := hev_jet (L ++ [α, ν]) μ X
      have hne : L ++ [α, ν] ≠ [1] := by
        intro hlen
        have := congrArg List.length hlen
        simp at this
      simpa [List.foldr_append, jet, hne] using this
    have hnl : JetVan
        (∑ i : Fin d, ∑ j : Fin d,
          ((Curv.lie_inner X ⁅B i, B j⁆ : ℝ) : ℂ) •
            (Curv.A_coord μ (B i) * Curv.A_coord ν (B j))) := by
      refine hJet_sum Finset.univ _ fun i _ => hJet_sum Finset.univ _ fun j _ => ?_
      by_cases hi : i = i0
      · by_cases hj : j = i0
        · subst hi hj
          simp [hJet_zero]
        · exact hJet_smul _ (hJet_mul_right _ (hA_van ν j hj))
      · exact hJet_smul _ (hJet_mul_left _ (hA_van μ i hi))
    rw [map_add, map_sub, sub_eq_add_neg]
    refine hJet_add (hJet_add hlin1 ?_) (hJet_deriv α hnl)
    have : -Curv.coordDeriv α (Curv.coordDeriv ν (Curv.A_coord μ X)) =
        (-1 : ℂ) • Curv.coordDeriv α (Curv.coordDeriv ν (Curv.A_coord μ X)) := by simp
    rw [this]
    exact hJet_smul (-1) hlin2
  have hF_van_ne : ∀ (μ ν : Fin 4) (i : Fin d), i ≠ i0 → JetVan (Curv.F_comp μ ν (B i)) := by
    intro μ ν i hi
    rw [hF_comp μ ν (B i)]
    have h1 : JetVan (Curv.coordDeriv μ (Curv.A_coord ν (B i))) := hJet_deriv μ (hA_van ν i hi)
    have h2 : JetVan (Curv.coordDeriv ν (Curv.A_coord μ (B i))) := hJet_deriv ν (hA_van μ i hi)
    have hnl : JetVan
        (∑ a : Fin d, ∑ b : Fin d,
          ((Curv.lie_inner (B i) ⁅B a, B b⁆ : ℝ) : ℂ) •
            (Curv.A_coord μ (B a) * Curv.A_coord ν (B b))) := by
      refine hJet_sum Finset.univ _ fun a _ => hJet_sum Finset.univ _ fun b _ => ?_
      by_cases ha : a = i0
      · by_cases hb : b = i0
        · subst ha hb; simp [hJet_zero]
        · exact hJet_smul _ (hJet_mul_right _ (hA_van ν b hb))
      · exact hJet_smul _ (hJet_mul_left _ (hA_van μ a ha))
    rw [sub_eq_add_neg]
    refine hJet_add (hJet_add h1 ?_) hnl
    have : -Curv.coordDeriv ν (Curv.A_coord μ (B i)) =
        (-1 : ℂ) • Curv.coordDeriv ν (Curv.A_coord μ (B i)) := by simp
    rw [this]
    exact hJet_smul (-1) h2
  have hcovF_van : ∀ (α μ ν : Fin 4) (X : Curv.Lie),
      JetVan (Curv.lie_comp (Curv.covDeriv α (Curv.F μ ν)) X) := by
    intro α μ ν X
    rw [hcov α (Curv.F μ ν) X]
    refine hJet_add ?_ ?_
    · rw [← Curv.F_comp_def μ ν X]
      exact hF_deriv_van α μ ν X
    · refine hJet_sum Finset.univ _ fun i _ => hJet_sum Finset.univ _ fun j _ => ?_
      by_cases hi : i = i0
      · by_cases hj : j = i0
        · subst hi hj; simp [hJet_zero]
        · rw [← Curv.F_comp_def μ ν (B j)]
          exact hJet_smul _ (hJet_mul_right _ (hF_van_ne μ ν j hj))
      · exact hJet_smul _ (hJet_mul_left _ (hA_van α i hi))
  have hInLieEom_van : ∀ {Φ : Curv.LiePoly}, Curv.InLieEom Φ →
      ∀ X : Curv.Lie, JetVan (Curv.lie_comp Φ X) := by
    intro Φ hΦ
    induction hΦ with
    | eom ν =>
        intro X
        unfold CurvaturePolynomialAlgebra.eomVector
        rw [map_sum, LinearMap.sum_apply]
        simp only [map_smul, LinearMap.smul_apply]
        exact hJet_sum Finset.univ _ fun μ _ => hJet_smul _ (hcovF_van μ μ ν X)
    | zero =>
        intro X
        simpa using hJet_zero
    | add _ _ ih1 ih2 =>
        intro X
        simpa using hJet_add (ih1 X) (ih2 X)
    | smul c _ ih =>
        intro X
        simpa using hJet_smul c (ih X)
    | covDeriv μ _ ih =>
        intro X
        rw [hcov μ _ X]
        refine hJet_add (hJet_deriv μ (ih X)) ?_
        exact hJet_sum Finset.univ _ fun i _ => hJet_sum Finset.univ _ fun j _ =>
          hJet_smul _ (hJet_mul_right _ (ih (B j)))
    | bracket_left A _ ih =>
        intro X
        rw [hbrack A _ X]
        exact hJet_sum Finset.univ _ fun i _ => hJet_sum Finset.univ _ fun j _ =>
          hJet_smul _ (hJet_mul_right _ (ih (B j)))
    | bracket_right B' _ ih =>
        intro X
        rw [hbrack _ B' X]
        exact hJet_sum Finset.univ _ fun i _ => hJet_sum Finset.univ _ fun j _ =>
          hJet_smul _ (hJet_mul_left _ (ih (B i)))
  have heom_ev_zero : ∀ P ∈ Curv.eomIdeal, ev (Curv.poly_to_coord P) = 0 := by
    intro P hP
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hP
    · intro Q hQ
      rcases hQ with ⟨X, Y, hX, rfl⟩ | ⟨m, T, hT, Φ, k, hk, rfl⟩
      · have hJ : JetVan (Curv.poly_to_coord (Curv.trace_pair X Y)) := by
          rw [htp X Y]
          exact hJet_sum Finset.univ _ fun i _ => hJet_sum Finset.univ _ fun j _ =>
            hJet_smul _ (hJet_mul_left _ (hInLieEom_van hX (B i)))
        exact hJ []
      · have hJ : JetVan (Curv.poly_to_coord (Curv.inv_contract m T hT Φ)) := by
          rw [hinv m T hT Φ]
          refine hJet_sum Finset.univ _ fun idx _ => hJet_smul _ ?_
          rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ k)]
          exact hJet_mul_left _ (hInLieEom_van hk (B (idx k)))
        exact hJ []
    · simp
    · intro x y _ _ hx hy; simp [hx, hy]
    · intro a x _ hx; simp [hx]
  intro hmem
  have hzero : ev (Curv.poly_to_coord Curv.tr_F_sq) = 0 := heom_ev_zero Curv.tr_F_sq hmem
  have hF_eval : ∀ (μ ν : Fin 4) (i : Fin d),
      ev (Curv.lie_comp (Curv.F μ ν) (B i)) =
        if i = i0 then (if μ = 1 ∧ ν = 2 then 1 else if ν = 1 ∧ μ = 2 then -1 else 0) else 0 := by
    intro μ ν i
    rw [← Curv.F_comp_def μ ν (B i), hF_comp μ ν (B i), map_add, map_sub]
    have h1 : ev (Curv.coordDeriv μ (Curv.A_coord ν (B i))) =
        if μ = 1 ∧ ν = 2 then ((Curv.lie_inner (B i) (B i0) : ℝ) : ℂ) else 0 := by
      have := hev_jet [μ] ν (B i)
      simp only [List.foldr_cons, List.foldr_nil, jet, List.cons.injEq, and_true] at this
      rw [this]
      split_ifs <;> simp
    have h2 : ev (Curv.coordDeriv ν (Curv.A_coord μ (B i))) =
        if ν = 1 ∧ μ = 2 then ((Curv.lie_inner (B i) (B i0) : ℝ) : ℂ) else 0 := by
      have := hev_jet [ν] μ (B i)
      simp only [List.foldr_cons, List.foldr_nil, jet, List.cons.injEq, and_true] at this
      rw [this]
      split_ifs <;> simp
    have h3 : ev (∑ a : Fin d, ∑ b : Fin d,
        ((Curv.lie_inner (B i) ⁅B a, B b⁆ : ℝ) : ℂ) •
          (Curv.A_coord μ (B a) * Curv.A_coord ν (B b))) = 0 := by
      simp only [map_sum, Algebra.smul_def, map_mul]
      refine Finset.sum_eq_zero fun a _ => Finset.sum_eq_zero fun b _ => ?_
      have hA0 : ev (Curv.A_coord μ (B a)) = 0 := by
        simpa [jet] using hev_jet [] μ (B a)
      simp [hA0]
    rw [h1, h2, h3, add_zero, hB_ortho i i0]
    by_cases hi : i = i0
    · subst hi
      fin_cases μ <;> fin_cases ν <;> simp
    · simp [hi]
  have htr_eval : ev (Curv.poly_to_coord Curv.tr_F_sq) = 2 := by
    rw [Curv.tr_F_sq_def, map_sum]
    have hterm : ∀ μ ν : Fin 4,
        ev (Curv.poly_to_coord
          (((minkowskiMetric μ μ * minkowskiMetric ν ν : ℝ) : ℂ) •
            Curv.trace_pair (Curv.F μ ν) (Curv.F μ ν))) =
          if (μ = 1 ∧ ν = 2) ∨ (ν = 1 ∧ μ = 2) then 1 else 0 := by
      intro μ ν
      rw [Algebra.smul_def, map_mul, Curv.poly_to_coord_algebraMap, map_mul, _hev_alg,
        htp (Curv.F μ ν) (Curv.F μ ν), map_sum]
      have hsum_ij :
          ∑ i : Fin d, ev (∑ j : Fin d,
            ((Curv.lie_inner (B i) (B j) : ℝ) : ℂ) •
              (Curv.lie_comp (Curv.F μ ν) (B i) * Curv.lie_comp (Curv.F μ ν) (B j))) =
          if (μ = 1 ∧ ν = 2) ∨ (ν = 1 ∧ μ = 2) then 1 else 0 := by
        rw [Finset.sum_eq_single i0]
        · rw [map_sum, Finset.sum_eq_single i0]
          · rw [Algebra.smul_def, map_mul, _hev_alg, map_mul, hB_ortho i0 i0, hF_eval μ ν i0]
            fin_cases μ <;> fin_cases ν <;> simp
          · intro j _ hj
            rw [Algebra.smul_def, map_mul, _hev_alg, hB_ortho i0 j]
            simp [Ne.symm hj]
          · intro h; exact absurd (Finset.mem_univ i0) h
        · intro i _ hi
          rw [map_sum]
          refine Finset.sum_eq_zero fun j _ => ?_
          rw [Algebra.smul_def, map_mul, _hev_alg, map_mul, hF_eval μ ν i]
          simp [hi]
        · intro h; exact absurd (Finset.mem_univ i0) h
      rw [hsum_ij]
      fin_cases μ <;> fin_cases ν <;>
        simp [minkowskiMetric, vec4, ofCoords, toCoords]
    simp_rw [map_sum, hterm]
    simp only [Fin.sum_univ_four, Fin.isValue]
    norm_num
  rw [htr_eval] at hzero
  norm_num at hzero

instance (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) : AddCommGroup Curv.Lie :=
  Curv.lieRingLie.toAddCommGroup

instance (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) : Module ℝ Curv.Lie :=
  Curv.lieAlgebraLie.toModule

instance (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) : AddCommGroup Curv.Poly :=
  inferInstance

instance (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) : Module ℂ Curv.Poly :=
  inferInstance

/-- Unified observable label indexing both local gauge-invariant curvature polynomials
$\mathcal{O}_P(x)$ (Jaffe–Witten §4, p. 6) and Wilson loop / character observables. -/
inductive ObservableLabel (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G)
  | localCurv (P : Curv.Poly) : ObservableLabel G Curv
  | wilsonChar (chi : ClassFunction G) : ObservableLabel G Curv

/-- Involution / Hermitian conjugation on `ObservableLabel`. -/
def ObservableLabel.conj {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G} :
    ObservableLabel G Curv → ObservableLabel G Curv
  | .localCurv P => .localCurv (Curv.conj P)
  | .wilsonChar chi => .wilsonChar (ClassFunction.conj chi)

/- ### 3. Wightman Axioms for 4D Quantum Yang–Mills Theory -/

/-- Recursive helper applying a finite list of smeared local curvature field operators to a domain state `ψ ∈ D`. -/
noncomputable def applySmearedFieldList {G ℋ : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    [AddCommGroup ℋ] [Module ℂ ℋ]
    (Curv : CurvaturePolynomialAlgebra G)
    (D : Submodule ℂ ℋ)
    (Φ : Curv.Poly →ₗ[ℂ] SchwartzMap MinkowskiSpace ℂ →ₗ[ℂ] (D →ₗ[ℂ] D)) :
    List (Curv.Poly × SchwartzMap MinkowskiSpace ℂ) → D → D
  | [], ψ => ψ
  | (P, f) :: rest, ψ =>
      let ψ' := applySmearedFieldList Curv D Φ rest ψ
      Φ P f ψ'

/-- Full Schwartz seminorm $\max_{k \le s,\, m \le s} \sup_x \|x\|^k \|D^m f(x)\|$,
    avoiding the scale-invariance degeneracy of the single diagonal seminorm
    `SchwartzMap.seminorm ℝ s s` (which is invariant under $f(x) \mapsto f(\lambda x)$ and
    would force every constant 1-point function $S_1$ to vanish). -/
noncomputable def schwartzFullSeminorm {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s : ℕ) : Seminorm ℝ (SchwartzMap E ℂ) :=
  (Finset.Iic (s, s)).sup (fun m : ℕ × ℕ => SchwartzMap.seminorm ℝ m.1 m.2)

/-- Relativistic Quantum Field Theory **Core** on $\mathbb{R}^{1,3}$ with compact simple gauge group $G$
and classical curvature polynomial algebra `Curv`, satisfying the Wightman Axioms (W0)–(W3),
local curvature operator-valued tempered distributions, and short-distance asymptotic freedom of
$\mathrm{Tr}(F_{\mu\nu} F^{\mu\nu})$.
This core structure captures precisely the data reconstructed from the Osterwalder–Schrader
Euclidean axioms by OS I/II (`osterwalder_schrader_reconstruction`, whose condition `[3]` provides
cyclicity over local curvature configurations `Curv.Poly`). The full Jaffe–Witten §4 structure
`WightmanQuantumYangMills` extends `WightmanCore` with local-curvature vacuum cyclicity (W4),
the decoupled quantum stress-energy tensor, and the short-distance OPE.
(Non-local Wilson loop operators are deferred to a follow-up PR.) -/
structure WightmanCore (G : Type*) (ℋ : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    (Curv : CurvaturePolynomialAlgebra G) where
  /-- Dense Poincaré-invariant linear subspace $\mathcal{D} \subset \mathcal{H}$ -/
  domain : Submodule ℂ ℋ
  domain_dense : Dense (domain : Set ℋ)

  /-- The normalized physical vacuum ground state $\Omega \in \mathcal{D}$ -/
  vacuum : ℋ
  vacuum_in_domain : vacuum ∈ domain
  vacuum_normalized : ‖vacuum‖ = 1

  /-- (W1) Unitary representation of the restricted Poincaré group $\mathcal{P}_+^\uparrow$ -/
  poincare_rep : PoincareGroup → (ℋ →L[ℂ] ℋ)
  poincare_id : poincare_rep PoincareGroup.id = ContinuousLinearMap.id ℂ ℋ
  /-- Full semidirect group homomorphism law: $U(g_1 g_2) = U(g_1) U(g_2)$ -/
  poincare_mul : ∀ g1 g2 g3 : PoincareGroup,
    PoincareGroup.IsProduct g1 g2 g3 →
    poincare_rep g3 = (poincare_rep g1).comp (poincare_rep g2)
  poincare_unitary : ∀ (g : PoincareGroup) (ψ φ : ℋ),
    inner ℂ (poincare_rep g ψ) (poincare_rep g φ) = (inner ℂ ψ φ : ℂ)
  poincare_domain_invariant : ∀ (g : PoincareGroup) (ψ : ℋ),
    ψ ∈ domain → poincare_rep g ψ ∈ domain
  poincare_vacuum_invariant : ∀ g : PoincareGroup, poincare_rep g vacuum = vacuum

  /-- Unbounded symmetric Energy-Momentum generators $P^\mu = (H, \mathbf{P})$ on $\mathcal{D}$ -/
  Hamiltonian : domain →ₗ[ℂ] ℋ
  Momentum : Fin 3 → (domain →ₗ[ℂ] ℋ)
  hamiltonian_domain_invariant : ∀ ψ : domain, Hamiltonian ψ ∈ domain
  momentum_domain_invariant : ∀ (i : Fin 3) (ψ : domain), Momentum i ψ ∈ domain
  hamiltonian_symmetric : ∀ ψ φ : domain,
    inner ℂ (Hamiltonian ψ) (φ : ℋ) = (inner ℂ (ψ : ℋ) (Hamiltonian φ) : ℂ)
  momentum_symmetric : ∀ (i : Fin 3) (ψ φ : domain),
    inner ℂ (Momentum i ψ) (φ : ℋ) = (inner ℂ (ψ : ℋ) (Momentum i φ) : ℂ)

  /-- Mutual commutativity of the four translation generators $[H, P^i] = 0$ and $[P^i, P^j] = 0$ on $\mathcal{D}$ -/
  hamiltonian_momentum_commute : ∀ (i : Fin 3) (ψ : domain),
    Hamiltonian ⟨Momentum i ψ, momentum_domain_invariant i ψ⟩ =
    Momentum i ⟨Hamiltonian ψ, hamiltonian_domain_invariant ψ⟩
  momentum_commute : ∀ (i j : Fin 3) (ψ : domain),
    Momentum i ⟨Momentum j ψ, momentum_domain_invariant j ψ⟩ =
    Momentum j ⟨Momentum i ψ, momentum_domain_invariant i ψ⟩

  /-- Stone's Theorem / Infinitesimal Generator Law on all of $\mathcal{D}$:
      `Hamiltonian` and `Momentum` are the strong derivatives of spacetime translations $U(a, I)$ at $0$. -/
  hamiltonian_generator : ∀ (ψ : domain),
    HasDerivAt (fun t : ℝ => poincare_rep (PoincareGroup.ofTranslation (vec4 t 0 0 0)) (ψ : ℋ))
      ((-Complex.I) • Hamiltonian ψ) 0
  momentum_generator : ∀ (i : Fin 3) (ψ : domain),
    HasDerivAt (fun s : ℝ => poincare_rep (PoincareGroup.ofTranslation (spatialVec i s)) (ψ : ℋ))
      (Complex.I • Momentum i ψ) 0

  /-- Ground-State Condition: $H\Omega = 0$ and $\mathbf{P}\Omega = 0$ (Zero vacuum energy) -/
  hamiltonian_vacuum : Hamiltonian ⟨vacuum, vacuum_in_domain⟩ = 0
  momentum_vacuum : ∀ i : Fin 3, Momentum i ⟨vacuum, vacuum_in_domain⟩ = 0

  /-- Vacuum Isolation and Uniqueness: $\ker(H) \cap \mathcal{D} = \mathbb{C}\Omega$ -/
  vacuum_unique : ∀ ψ : domain, Hamiltonian ψ = 0 → ∃ c : ℂ, (ψ : ℋ) = c • vacuum

  /-- (W2) Relativistic Spectral Condition: For every state $\psi \in \mathcal{D}$,
      the expectation four-vector lies in `ClosedForwardLightCone` ($\bar{V}_+$). -/
  spectral_condition : ∀ ψ : domain,
    ofCoords ![ (inner ℂ (ψ : ℋ) (Hamiltonian ψ)).re,
                (inner ℂ (ψ : ℋ) (Momentum 0 ψ)).re,
                (inner ℂ (ψ : ℋ) (Momentum 1 ψ)).re,
                (inner ℂ (ψ : ℋ) (Momentum 2 ψ)).re ] ∈ ClosedForwardLightCone

  /-- (Jaffe–Witten §4, p. 6; Streater–Wightman 1964)
      Local Quantum Fields formulated strictly as Operator-Valued Tempered Distributions
      mapping each classical curvature polynomial `P` and Schwartz test function `f`
      to a linear endomorphism of the dense invariant domain `domain ⊆ ℋ`.
      Pointwise operators do not exist in 4D QFT due to short-distance singularities;
      all quantum fields are operator-valued tempered distributions. -/
  smeared_field : Curv.Poly →ₗ[ℂ] (SchwartzMap MinkowskiSpace ℂ →ₗ[ℂ] (domain →ₗ[ℂ] domain))

    /-- Temperedness (Continuity): For each state pair $\psi, \phi \in \mathcal{D}$ and polynomial $P \in \mathrm{Poly}$,
      the matrix element functional $f \mapsto \langle \phi, \mathcal{O}_P(f)\psi \rangle$ is a tempered distribution on $\mathcal{S}(\mathbb{R}^{1,3})$. -/
  smeared_field_tempered : ∀ (P : Curv.Poly) (ψ φ : domain),
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ f : SchwartzMap MinkowskiSpace ℂ,
        ‖inner ℂ (φ : ℋ) (smeared_field P f ψ : ℋ)‖ ≤ C * schwartzFullSeminorm k f

  /-- Faithful On-Shell Representation (Jaffe–Witten §4, p. 6):
      Every classical gauge-invariant curvature polynomial $P \notin \mathcal{I}_{\mathrm{EOM}}$
      (non-zero modulo the classical Yang–Mills equations of motion $D^\mu F_{\mu\nu} = 0$)
      acts non-trivially on the vacuum state through some Schwartz test function
      $f \in \mathcal{S}(\mathbb{R}^{1,3})$. Off-shell EOM polynomials are excluded because
      their separated-point correlators vanish by the Schwinger–Dyson equations. -/
  smeared_field_non_trivial : ∀ (P : Curv.Poly),
    P ∉ Curv.eomIdeal → ∃ (f : SchwartzMap MinkowskiSpace ℂ),
      (smeared_field P f ⟨vacuum, vacuum_in_domain⟩ : ℋ) ≠ 0

  /-- Action of Poincaré transformations on Schwartz test functions by pullback
      $(g \cdot f)(x) = f(\Lambda^{-1}(x - a))$, characterized by $(g \cdot f)(\Lambda x + a) = f(x)$. -/
  test_poincare_action : PoincareGroup → (SchwartzMap MinkowskiSpace ℂ →ₗ[ℂ] SchwartzMap MinkowskiSpace ℂ)
  test_poincare_action_apply : ∀ (g : PoincareGroup) (f : SchwartzMap MinkowskiSpace ℂ) (x : MinkowskiSpace),
    test_poincare_action g f (euclideanTransform g.lorentz g.translation x) = f x

  /-- (W1) Poincaré Covariance of Smeared Local Fields:
      $U(g) \mathcal{O}_P(f) U(g)^{-1} = \mathcal{O}_{\Lambda \cdot P}(g \cdot f)$ on $\mathcal{D}$. -/
  smeared_field_poincare_covariant :
    ∀ (g : PoincareGroup) (P : Curv.Poly) (f : SchwartzMap MinkowskiSpace ℂ) (ψ : domain),
      poincare_rep g (smeared_field P f ψ : ℋ) =
        (smeared_field (Curv.transform g.lorentz P) (test_poincare_action g f)
          ⟨poincare_rep g (ψ : ℋ), poincare_domain_invariant g (ψ : ℋ) ψ.2⟩ : ℋ)

  /-- (W3) Microcausality (Locality) of Smeared Fields:
      Smeared field operators commute on `domain` whenever their test functions have
      spacelike separated supports. -/
  smeared_field_local :
    ∀ (P Q : Curv.Poly) (f g : SchwartzMap MinkowskiSpace ℂ),
      SchwartzSpacelikeSeparated f g →
      (smeared_field P f).comp (smeared_field Q g) =
      (smeared_field Q g).comp (smeared_field P f)

  /-- Normalization of the unit polynomial $1 \in \mathrm{Poly}$ as the Hilbert-space identity
      operator: $\mathcal{O}_1(f)\psi = (\int f)\, \psi$. -/
  smeared_field_one :
    ∀ (f : SchwartzMap MinkowskiSpace ℂ) (ψ : domain),
      (smeared_field 1 f ψ : ℋ) = (∫ x : MinkowskiSpace, f x) • (ψ : ℋ)

  /-- Pointwise field matrix element (sesquilinear form on `domain × domain`), NOT an
      operator into `ℋ`. By translation covariance on smooth vectors in `domain`, the matrix
      element $x \mapsto \langle \phi, \mathcal{O}_P(x)\psi \rangle$ is a smooth function even though
      $\mathcal{O}_P(x)\psi$ is not a vector in $\mathcal{H}$ (Reed & Simon Vol. II, §X.7). -/
  local_field_form : Curv.Poly → MinkowskiSpace → domain → domain → ℂ
  local_field_form_smul_left : ∀ P x (c : ℂ) (φ ψ : domain),
    local_field_form P x (c • φ) ψ = starRingEnd ℂ c * local_field_form P x φ ψ
  local_field_form_add_left : ∀ P x (φ1 φ2 ψ : domain),
    local_field_form P x (φ1 + φ2) ψ = local_field_form P x φ1 ψ + local_field_form P x φ2 ψ
  local_field_form_smul_right : ∀ P x (c : ℂ) (φ ψ : domain),
    local_field_form P x φ (c • ψ) = c * local_field_form P x φ ψ
  local_field_form_add_right : ∀ P x (φ ψ1 ψ2 : domain),
    local_field_form P x φ (ψ1 + ψ2) = local_field_form P x φ ψ1 + local_field_form P x φ ψ2

  /-- Continuity of pointwise field matrix elements on $\mathbb{R}^{1,3}$, preventing measure-zero
      overwrites at single points (e.g. $x = 0$ in the OPE) or rays (e.g. $\lambda x$ in UV scaling). -/
  local_field_form_continuous : ∀ (P : Curv.Poly) (φ ψ : domain),
    Continuous (fun x : MinkowskiSpace => local_field_form P x φ ψ)

  /-- Normalization of the unit polynomial $1 \in \mathrm{Poly}$ on `local_field_form`. -/
  local_field_form_one : ∀ (x : MinkowskiSpace) (φ ψ : domain),
    local_field_form 1 x φ ψ = inner ℂ (φ : ℋ) (ψ : ℋ)

  /-- Streater–Wightman Axiom 2 (Field Hermiticity Involution, Streater & Wightman 1964):
      Hermitian conjugation of classical curvature polynomials $P \mapsto P^*$
      corresponds to operator adjoint on the dense invariant domain $\mathcal{D}$:
      $\langle \phi, \mathcal{O}_P(x)\psi \rangle = \overline{\langle \psi, \mathcal{O}_{P^*}(x)\phi \rangle}$. -/
  local_field_form_conj : ∀ (P : Curv.Poly) (x : MinkowskiSpace) (φ ψ : domain),
    local_field_form (Curv.conj P) x φ ψ = starRingEnd ℂ (local_field_form P x ψ φ)

  /-- Compatibility between the smeared operator-valued distribution and the pointwise
      sesquilinear form on `domain`: the integrand is Bochner-integrable and its integral equals
      the matrix element of the smeared operator. -/
  smeared_field_form_compatibility : ∀ (P : Curv.Poly) (f : SchwartzMap MinkowskiSpace ℂ)
    (φ ψ : domain),
    Integrable (fun x : MinkowskiSpace => (f x) * (local_field_form P x φ ψ)) ∧
    inner ℂ (φ : ℋ) (smeared_field P f ψ : ℋ) =
      ∫ x : MinkowskiSpace, (f x) * (local_field_form P x φ ψ)

  /-- The vacuum Wightman two-point correlation function $\mathcal{W}_2(P, Q)(x)$ at non-coincident
      points $x \neq 0$ (smooth on $\mathbb{R}^{1,3} \setminus \{0\}$ by the Bargmann–Hall–Wightman theorem). -/
  wightman_two_point : Curv.Poly → Curv.Poly → { x : MinkowskiSpace // x ≠ 0 } → ℂ

  /-- Continuity of `wightman_two_point` on $\mathbb{R}^{1,3} \setminus \{0\}$, preventing
      measure-zero overwrites along spacelike rays $\lambda x$ ($\lambda > 0$). -/
  wightman_two_point_continuous : ∀ (P Q : Curv.Poly),
    Continuous (wightman_two_point P Q)

  /-- Distributional compatibility between the non-coincident Wightman two-point function
      `wightman_two_point` and the vacuum correlation of two smeared field operators
      $\langle \Omega, \Phi(P, f) \Phi(Q, g) \Omega \rangle_{\mathcal{H}}$ for test functions
      $f, g \in \mathcal{S}(\mathbb{R}^{1,3})$ with disjoint supports ($\mathrm{supp}(f) \cap
      \mathrm{supp}(g) = \emptyset$, so $x - y \neq 0$ on $\mathrm{supp}(f) \times \mathrm{supp}(g)$),
      with joint Bochner integrability on $\mathbb{R}^{1,3} \times \mathbb{R}^{1,3}$ for Fubini legality. -/
  wightman_two_point_smeared_compatibility :
    ∀ (P Q : Curv.Poly) (f g : SchwartzMap MinkowskiSpace ℂ),
      Disjoint (tsupport (f : MinkowskiSpace → ℂ)) (tsupport (g : MinkowskiSpace → ℂ)) →
      Integrable (fun p : MinkowskiSpace × MinkowskiSpace =>
        (f p.1) * (g p.2) *
          (if hxy : p.1 - p.2 ≠ 0 then wightman_two_point P Q ⟨p.1 - p.2, hxy⟩ else 0)) ∧
      inner ℂ (vacuum : ℋ)
        (smeared_field P f (smeared_field Q g ⟨vacuum, vacuum_in_domain⟩) : ℋ) =
        ∫ x : MinkowskiSpace, ∫ y : MinkowskiSpace,
          (f x) * (g y) * (if hxy : x - y ≠ 0 then wightman_two_point P Q ⟨x - y, hxy⟩ else 0)

  /-- Pointwise two-field sesquilinear form $\mathcal{F}_2(P, Q; x, y)(\varphi, \psi)$ on the
      dense invariant domain for non-coincident points $x \neq y$, extending `local_field_form` to
      products of two local curvature insertions. -/
  local_two_field_form :
    Curv.Poly → Curv.Poly → { p : MinkowskiSpace × MinkowskiSpace // p.1 ≠ p.2 } →
    domain → domain → ℂ

  /-- Continuity of `local_two_field_form` on non-coincident pairs $\{(x, y) : x \neq y\}$,
      preventing measure-zero overwrites along OPE rays $(x + \lambda z, x)$. -/
  local_two_field_form_continuous : ∀ (P Q : Curv.Poly) (φ ψ : domain),
    Continuous (fun p => local_two_field_form P Q p φ ψ)

  /-- Compatibility between the product of two smeared field operators on `domain` and the
      non-coincident two-field sesquilinear form `local_two_field_form` on disjointly supported
      Schwartz test functions, with joint Bochner integrability on $\mathbb{R}^{1,3} \times \mathbb{R}^{1,3}$. -/
  smeared_two_field_form_compatibility :
    ∀ (P Q : Curv.Poly) (f g : SchwartzMap MinkowskiSpace ℂ) (φ ψ : domain),
      Disjoint (tsupport (f : MinkowskiSpace → ℂ)) (tsupport (g : MinkowskiSpace → ℂ)) →
      Integrable (fun p : MinkowskiSpace × MinkowskiSpace =>
        (f p.1) * (g p.2) *
          (if hxy : p.1 ≠ p.2 then local_two_field_form P Q ⟨p, hxy⟩ φ ψ else 0)) ∧
      inner ℂ (φ : ℋ) (smeared_field P f (smeared_field Q g ψ) : ℋ) =
        ∫ x : MinkowskiSpace, ∫ y : MinkowskiSpace,
          (f x) * (g y) * (if hxy : x ≠ y then local_two_field_form P Q ⟨(x, y), hxy⟩ φ ψ else 0)

  /-- Identification of the vacuum expectation value of `local_two_field_form` with the
      translation-invariant two-point Wightman function `wightman_two_point`. -/
  wightman_two_point_eq_local_two_field_vacuum :
    ∀ (P Q : Curv.Poly) (x y : MinkowskiSpace) (hxy : x ≠ y),
      local_two_field_form P Q ⟨(x, y), hxy⟩ ⟨vacuum, vacuum_in_domain⟩ ⟨vacuum, vacuum_in_domain⟩ =
        wightman_two_point P Q ⟨x - y, sub_ne_zero.mpr hxy⟩

  /-- Short-Distance Asymptotic Freedom for the Scalar Gluonium Density $\mathrm{Tr}(F_{\mu\nu} F^{\mu\nu})$
      (Jaffe–Witten §4, p. 6):
      Scoped specifically to the unique dimension-4 CP-even scalar `Curv.tr_F_sq` (which has no
      renormalization-group mixing partners and transforms isotropically under $\mathrm{SO}^+(1,3)$).
      At non-coincident spacelike separation ($\eta(x, x) < 0$), the connected two-point Wightman function
      scales as $\lambda \to 0^+$ with Lorentz-invariant power $\lambda^{-2d} (-\log \lambda)^{-\gamma}$
      ($d = 4$, $\gamma = 2$):
      $$\lim_{\lambda \to 0^+} \lambda^{2d} (-\log \lambda)^{\gamma} \mathrm{Re}\,\mathcal{W}_{2, c}(F^2, F^2)(\lambda x) = \frac{c_{F^2}}{(-\eta(x, x))^d}$$ -/
  short_distance_asymptotic_freedom :
    ∀ (x : MinkowskiSpace) (hx : x ≠ 0),
      SpacelikeSeparated x 0 →
      let P := Curv.tr_F_sq
      let d := Curv.classicalDim P
      let γ := Curv.anomalous_exponent P
      let c_P := Curv.uv_two_point_coeff P
      let vac : domain := ⟨vacuum, vacuum_in_domain⟩
      Filter.Tendsto
        (fun (scale : ℝ) =>
          if h_scale : scale ≠ 0 then
            have h_scaled : scale • x ≠ 0 := smul_ne_zero h_scale hx
            (scale ^ (2 * d)) * ((-Real.log scale) ^ γ) *
            (wightman_two_point (Curv.conj P) P ⟨scale • x, h_scaled⟩ -
              local_field_form (Curv.conj P) (scale • x) vac vac *
                local_field_form P 0 vac vac).re
          else 0)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (c_P / ((-minkowskiInner x x) ^ d)))

/-- A state-independent spatial-slice cutoff sequence $f_k(x^0, \mathbf{x}) = \chi(x^0) h_k(\mathbf{x})$
    with a fixed real-valued normalized time profile $\chi \in \mathcal{S}(\mathbb{R})$ ($\int \chi = 1$)
    and spatial plateau cutoffs $h_k : \mathbb{R}^3 \to [0, 1]$ satisfying $h_k(\mathbf{x}) = 1$ for
    $\|\mathbf{x}\| \le k$. Pins down both sign and normalization of spatial charge integrals. -/
def IsSpatialSliceCutoffSeq (seq : ℕ → SchwartzMap MinkowskiSpace ℂ) : Prop :=
  ∃ (χ : SchwartzMap ℝ ℝ) (h : ℕ → (Fin 3 → ℝ) → ℝ),
    (∫ t : ℝ, χ t) = 1 ∧
    (∀ (k : ℕ) (y : Fin 3 → ℝ), 0 ≤ h k y ∧ h k y ≤ 1) ∧
    (∀ (k : ℕ) (y : Fin 3 → ℝ), ‖y‖ ≤ (k : ℝ) → h k y = 1) ∧
    (∀ (k : ℕ) (x : MinkowskiSpace), seq k x =
      ((χ (toCoords x 0) * h k (fun i => toCoords x (Fin.succ i)) : ℝ) : ℂ))

/-- Full Relativistic Quantum Yang–Mills Theory on $\mathbb{R}^{1,3}$ with compact simple gauge group $G$
and classical curvature polynomial algebra `Curv`, extending `WightmanCore` with the Jaffe–Witten §4
dynamical requirements:
- a **decoupled** quantum renormalized stress-energy tensor `stress_energy_field` / `stress_energy_form`
  (leaving its quantum trace $\sum_\mu \eta^{\mu\mu} T_{\mu\mu}$ unconstrained so the trace anomaly is permitted), and
- the short-distance Operator Product Expansion (OPE) with logarithmic RG slack across all domain matrix elements.
(Non-local Wilson loop operators $W(\gamma, \chi)$ are deferred to a follow-up PR so the axioms avoid
trivial constant-holonomy satisfaction and unregularized loop curves.) -/
structure WightmanQuantumYangMills (G : Type*) (ℋ : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    (Curv : CurvaturePolynomialAlgebra G) extends WightmanCore G ℋ Curv where
  /-- (W4) Vacuum Cyclicity under Smeared Local Curvature Fields:
      Polynomials of smeared local curvature fields acting on the vacuum $\Omega$ span a dense
      subspace of $\mathcal{H}$.
      Kept on `WightmanQuantumYangMills` (rather than `WightmanCore`) because
      `OsterwalderSchraderYangMills` carries both `.localCurv` and `.wilsonChar` labels without
      forcing Wilson characters into the closed span of local curvature insertions; OS
      reconstruction `[3]` is scoped to local curvature configurations (`Curv.Poly`). -/
  smeared_field_cyclic :
    Dense ((Submodule.span ℂ (Set.range (fun ops : List (Curv.Poly × SchwartzMap MinkowskiSpace ℂ) =>
      (applySmearedFieldList Curv domain smeared_field ops
        ⟨vacuum, vacuum_in_domain⟩ : ℋ)))) : Set ℋ)

  /-- Quantum renormalized stress-energy tensor $T_{\mu\nu}(f)$ as operator-valued tempered
      distributions on `domain`, decoupled from the classically traceless polynomial `Curv.stress_energy`
      so that the quantum trace anomaly ($\sum_\mu \eta^{\mu\mu} T_{\mu\mu} \neq 0$) is permitted. -/
  stress_energy_field :
    Fin 4 → Fin 4 → (SchwartzMap MinkowskiSpace ℂ →ₗ[ℂ] (domain →ₗ[ℂ] domain))

  /-- Temperedness of the quantum stress-energy tensor distributions on `domain × domain`. -/
  stress_energy_field_tempered : ∀ (μ ν : Fin 4) (ψ φ : domain),
    ∃ (C : ℝ) (k : ℕ), 0 < C ∧
      ∀ f : SchwartzMap MinkowskiSpace ℂ,
        ‖inner ℂ (φ : ℋ) (stress_energy_field μ ν f ψ : ℋ)‖ ≤
          C * schwartzFullSeminorm k f

  /-- Local Stress-Energy Tensor Symmetry (Jaffe–Witten §4, p. 6):
      $T_{\mu\nu}(f) = T_{\nu\mu}(f)$ on `domain`. -/
  stress_tensor_symmetric : ∀ (μ ν : Fin 4) (f : SchwartzMap MinkowskiSpace ℂ),
    stress_energy_field μ ν f = stress_energy_field ν μ f

  /-- Rank-2 Lorentz/Poincaré covariance of the quantum stress-energy tensor:
      $U(g) T_{\mu\nu}(f) U(g)^{-1} = \sum_{\mu',\nu'} \Lambda^{\mu'}{}_\mu \Lambda^{\nu'}{}_\nu T_{\mu'\nu'}(g \cdot f)$. -/
  stress_energy_poincare_covariant :
    ∀ (g : PoincareGroup) (μ ν : Fin 4) (f : SchwartzMap MinkowskiSpace ℂ) (ψ : domain),
      poincare_rep g (stress_energy_field μ ν f ψ : ℋ) =
        ∑ μ' : Fin 4, ∑ ν' : Fin 4,
          ((g.lorentz μ' μ * g.lorentz ν' ν : ℝ) : ℂ) •
            (stress_energy_field μ' ν' (test_poincare_action g f)
              ⟨poincare_rep g (ψ : ℋ), poincare_domain_invariant g (ψ : ℋ) ψ.2⟩ : ℋ)

  /-- Microcausality of the quantum stress-energy tensor with itself. -/
  stress_energy_local :
    ∀ (μ₁ ν₁ μ₂ ν₂ : Fin 4) (f g : SchwartzMap MinkowskiSpace ℂ),
      SchwartzSpacelikeSeparated f g →
      (stress_energy_field μ₁ ν₁ f).comp (stress_energy_field μ₂ ν₂ g) =
      (stress_energy_field μ₂ ν₂ g).comp (stress_energy_field μ₁ ν₁ f)

  /-- Microcausality of the quantum stress-energy tensor with all local curvature fields. -/
  stress_energy_local_with_field :
    ∀ (μ ν : Fin 4) (P : Curv.Poly) (f g : SchwartzMap MinkowskiSpace ℂ),
      SchwartzSpacelikeSeparated f g →
      (stress_energy_field μ ν f).comp (smeared_field P g) =
      (smeared_field P g).comp (stress_energy_field μ ν f)

  /-- Stress-Energy Generator Property (Jaffe–Witten §4, p. 6):
      A single state-independent normalized spatial-slice cutoff sequence $f_k(x^0, \mathbf{x}) = \chi(x^0) h_k(\mathbf{x})$
      gives weak convergence $\langle \varphi, T_{00}(f_k)\psi \rangle \to \langle \varphi, H\psi \rangle$
      on the dense domain $\mathcal{D}$. Weak convergence is used because for fixed $\chi(x^0)$ and scaled
      spatial plateau $h(\mathbf{x}/k)$, strong convergence of $T_{0i}(f_k)\Omega$ diverges as $k^{1/2}$ in 4D QFT. -/
  stress_tensor_generates_hamiltonian :
    ∃ (seq : ℕ → SchwartzMap MinkowskiSpace ℂ),
      IsSpatialSliceCutoffSeq seq ∧
      ∀ (φ ψ : domain),
        Filter.Tendsto (fun k => inner ℂ (φ : ℋ) (stress_energy_field 0 0 (seq k) ψ : ℋ))
          Filter.atTop (nhds (inner ℂ (φ : ℋ) (Hamiltonian ψ)))

  /-- Stress-Energy Momentum Generator Property (Jaffe–Witten §4, p. 6):
      Under the mostly-minus metric $\eta = \mathrm{diag}(+1, -1, -1, -1)$ with lower-index
      stress-energy tensor $T_{\mu\nu}$ (`stress_energy_field μ ν`), a single state-independent
      normalized spatial-slice cutoff sequence $f_k(x^0, \mathbf{x}) = \chi(x^0) h_k(\mathbf{x})$
      gives weak convergence $\langle \varphi, T_{0,i+1}(f_k)\psi \rangle \to \langle \varphi, -P^i\psi \rangle$
      on the dense domain $\mathcal{D}$. -/
  stress_tensor_generates_momentum : ∀ (i : Fin 3),
    ∃ (seq : ℕ → SchwartzMap MinkowskiSpace ℂ),
      IsSpatialSliceCutoffSeq seq ∧
      ∀ (φ ψ : domain),
        Filter.Tendsto (fun k => inner ℂ (φ : ℋ) (stress_energy_field 0 (Fin.succ i) (seq k) ψ : ℋ))
          Filter.atTop (nhds (inner ℂ (φ : ℋ) (-Momentum i ψ)))

  /-- Pointwise matrix element (sesquilinear form on `domain × domain`) of the quantum
      stress-energy tensor $T_{\mu\nu}(x)$, decoupled from `Curv.stress_energy`. -/
  stress_energy_form : Fin 4 → Fin 4 → MinkowskiSpace → domain → domain → ℂ
  stress_energy_form_symm : ∀ (μ ν : Fin 4) (x : MinkowskiSpace) (φ ψ : domain),
    stress_energy_form μ ν x φ ψ = stress_energy_form ν μ x φ ψ
  stress_energy_form_smul_left : ∀ (μ ν : Fin 4) (x : MinkowskiSpace) (c : ℂ) (φ ψ : domain),
    stress_energy_form μ ν x (c • φ) ψ = starRingEnd ℂ c * stress_energy_form μ ν x φ ψ
  stress_energy_form_add_left : ∀ (μ ν : Fin 4) (x : MinkowskiSpace) (φ1 φ2 ψ : domain),
    stress_energy_form μ ν x (φ1 + φ2) ψ =
      stress_energy_form μ ν x φ1 ψ + stress_energy_form μ ν x φ2 ψ
  stress_energy_form_smul_right : ∀ (μ ν : Fin 4) (x : MinkowskiSpace) (c : ℂ) (φ ψ : domain),
    stress_energy_form μ ν x φ (c • ψ) = c * stress_energy_form μ ν x φ ψ
  stress_energy_form_add_right : ∀ (μ ν : Fin 4) (x : MinkowskiSpace) (φ ψ1 ψ2 : domain),
    stress_energy_form μ ν x φ (ψ1 + ψ2) =
      stress_energy_form μ ν x φ ψ1 + stress_energy_form μ ν x φ ψ2
  /-- Self-adjointness / Hermiticity of the quantum stress-energy tensor:
      $\langle \phi, T_{\mu\nu}(x)\psi \rangle = \overline{\langle \psi, T_{\mu\nu}(x)\phi \rangle}$. -/
  stress_energy_form_conj : ∀ (μ ν : Fin 4) (x : MinkowskiSpace) (φ ψ : domain),
    stress_energy_form μ ν x φ ψ = starRingEnd ℂ (stress_energy_form μ ν x ψ φ)
  /-- Continuity of pointwise stress-energy matrix elements on $\mathbb{R}^{1,3}$. -/
  stress_energy_form_continuous : ∀ (μ ν : Fin 4) (φ ψ : domain),
    Continuous (fun x : MinkowskiSpace => stress_energy_form μ ν x φ ψ)
  /-- Compatibility between `stress_energy_field` and `stress_energy_form`, with Bochner integrability. -/
  stress_energy_form_compatibility : ∀ (μ ν : Fin 4) (f : SchwartzMap MinkowskiSpace ℂ)
    (φ ψ : domain),
    Integrable (fun x : MinkowskiSpace => (f x) * (stress_energy_form μ ν x φ ψ)) ∧
    inner ℂ (φ : ℋ) (stress_energy_field μ ν f ψ : ℋ) =
      ∫ x : MinkowskiSpace, (f x) * (stress_energy_form μ ν x φ ψ)

  /-- Local Conservation of the Stress-Energy Tensor $\partial^\mu T_{\mu\nu}(x) = 0$ (Jaffe–Witten §4, p. 6):
      For every state pair $\varphi, \psi \in \mathcal{D}$, spacetime point $x \in \mathbb{R}^{1,3}$,
      and index $\nu \in \mathrm{Fin}\, 4$, the matrix elements of $T_{\mu\nu}$ are differentiable along
      each coordinate axis and satisfy $\sum_{\mu} \eta^{\mu\mu} \partial_\mu \langle \varphi, T_{\mu\nu}(x)\psi \rangle = 0$. -/
  stress_tensor_conserved : ∀ (ν : Fin 4) (x : MinkowskiSpace) (φ ψ : domain),
    ∃ (dT : Fin 4 → ℂ),
      (∀ μ : Fin 4,
        HasDerivAt
          (fun s : ℝ =>
            stress_energy_form μ ν
              (ofCoords (fun α => toCoords x α + (if α = μ then s else 0))) φ ψ)
          (dT μ) 0) ∧
      ∑ μ : Fin 4, ((minkowskiMetric μ μ : ℝ) : ℂ) * dT μ = 0

  /-- Short-Distance Operator Product Expansion (OPE) (Jaffe–Witten §4, p. 6):
      For any local curvature polynomials $P, Q$ and truncation dimension $D \in \mathbb{N}$,
      there exists a finite set of basis polynomials $\{R_k\}$ of dimension $\le D$ such that
      for all states $\varphi, \psi \in \mathcal{D}$, basepoints $x \in \mathbb{R}^{1,3}$, and
      spacelike separations ($z \neq 0$, $\eta(z, z) < 0$), as $\lambda \to 0^+$,
      the non-coincident two-field matrix element $\langle \varphi, \mathcal{O}_P(x + \lambda z)\mathcal{O}_Q(x)\psi \rangle$
      agrees with the asymptotic freedom OPE expansion using the **same** state- and basepoint-independent
      Wilson coefficients `Curv.ope_coeff P Q R (λ z)`, up to logarithmic RG corrections
      ($\varepsilon > 0$ slack in $\lambda^{\dim P + \dim Q - D + \varepsilon}$).
      Quantifying over all $\varphi, \psi \in \mathcal{D}$ prevents trivial satisfaction via `basis = {1}`. -/
  operator_product_expansion :
    ∀ (P Q : Curv.Poly) (D : ℕ),
      Curv.classicalDim P + Curv.classicalDim Q ≤ D →
      ∃ (basis : Finset Curv.Poly),
        (∀ R ∈ basis, Curv.classicalDim R ≤ D) ∧
        ∀ (φ ψ : domain) (x z : MinkowskiSpace) (hz : z ≠ 0),
          SpacelikeSeparated z 0 →
          ∀ ε : ℝ, 0 < ε →
            Filter.Tendsto
              (fun (scale : ℝ) =>
                if h_scale : scale ≠ 0 then
                  have h_ne : x + scale • z ≠ x := by
                    intro h; exact smul_ne_zero h_scale hz (by simpa using h)
                  (scale ^ (((Curv.classicalDim P + Curv.classicalDim Q : ℝ) - (D : ℝ)) + ε)) *
                  ‖local_two_field_form P Q ⟨(x + scale • z, x), h_ne⟩ φ ψ -
                     ∑ R ∈ basis, (Curv.ope_coeff P Q R (scale • z)) *
                       local_field_form R x φ ψ‖
                else 0)
              (nhdsWithin 0 (Set.Ioi 0))
              (nhds 0)

/- ### 4. The Mass Gap -/

/-- A `WightmanCore` theory has a strictly positive mass gap $\Delta > 0$
if every state $\psi \in \mathcal{D}$ orthogonal to the vacuum has energy bounded below by $\Delta \|\psi\|$,
and the mass spectrum is finite $m < \infty$ with physical excitation states (Jaffe–Witten 2000, Section 4, p. 6). -/
def HasMassGapCore (G : Type*) (ℋ : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    {Curv : CurvaturePolynomialAlgebra G}
    (theory : WightmanCore G ℋ Curv) : Prop :=
  ∃ Δ : ℝ, 0 < Δ ∧
    (∀ ψ : theory.domain,
      inner ℂ theory.vacuum (ψ : ℋ) = (0 : ℂ) →
      Δ * ‖(ψ : ℋ)‖ ≤ ‖theory.Hamiltonian ψ‖) ∧
    (∃ (M : ℝ) (ψ : theory.domain),
      0 < M ∧ inner ℂ theory.vacuum (ψ : ℋ) = (0 : ℂ) ∧ (ψ : ℋ) ≠ 0 ∧
      ‖theory.Hamiltonian ψ‖ ≤ M * ‖(ψ : ℋ)‖)

/-- A Wightman Quantum Yang–Mills theory has a strictly positive mass gap $\Delta > 0$
if every state $\psi \in \mathcal{D}$ orthogonal to the vacuum has energy bounded below by $\Delta \|\psi\|$,
and the mass spectrum is finite $m < \infty$ with physical excitation states (Jaffe–Witten 2000, Section 4, p. 6). -/
def HasMassGap (G : Type*) (ℋ : Type*)
    [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    [NormedAddCommGroup ℋ] [InnerProductSpace ℂ ℋ] [CompleteSpace ℋ] [SeparableSpace ℋ]
    {Curv : CurvaturePolynomialAlgebra G}
    (theory : WightmanQuantumYangMills G ℋ Curv) : Prop :=
  HasMassGapCore G ℋ theory.toWightmanCore

/- ### 5. Osterwalder–Schrader Euclidean Framework (OS I pp. 88–89; OS II pp. 282, 287) -/

/-- Safe bounded index reversal for reflected Euclidean configurations. -/
def safeReflectIndex {n : ℕ} (k : Fin n) : Fin n :=
  ⟨n - 1 - k.val, by omega⟩

/-- Safe bounded concatenation index for mixed OS configurations $(x_0, \dots, x_{n-1}) \mapsto (\theta x_{n-1}, \dots, \theta x_0)$
    and $(y_0, \dots, y_{m-1})$, matching Osterwalder–Schrader I, p. 88, $(\Theta f_n^\star \otimes g_m)$. -/
def safeReflectConcatMixed {n m : ℕ}
    (x : Fin n → EuclideanSpace4) (y : Fin m → EuclideanSpace4)
    (k : Fin (n + m)) : EuclideanSpace4 :=
  if h : k.val < n then
    let idx : Fin n := ⟨n - 1 - k.val, by omega⟩
    timeReflect (x idx)
  else
    let idx : Fin m := ⟨k.val - n, by omega⟩
    y idx

/-- Safe bounded concatenation for mixed observable labels $(\ell_0, \dots, \ell_{n-1}) \mapsto (\ell_{n-1}^\star, \dots, \ell_0^\star)$
    and $(\ell'_0, \dots, \ell'_{m-1})$, matching OS I, p. 88. -/
def safeReflectConcatLabels {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G} {n m : ℕ}
    (ops1 : Fin n → ObservableLabel G Curv) (ops2 : Fin m → ObservableLabel G Curv)
    (k : Fin (n + m)) : ObservableLabel G Curv :=
  if h : k.val < n then
    let idx : Fin n := ⟨n - 1 - k.val, by omega⟩
    (ops1 idx).conj
  else
    let idx : Fin m := ⟨k.val - n, by omega⟩
    ops2 idx

/-- Reverses and conjugates a single $n$-tuple of observable labels. -/
def reverseConjLabels {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G} {n : ℕ}
    (ops : Fin n → ObservableLabel G Curv) (i : Fin n) : ObservableLabel G Curv :=
  (ops ⟨n - 1 - i.val, by omega⟩).conj

/-- Reverses and time-reflects a single $n$-point Euclidean configuration. -/
def reverseReflectConfig {n : ℕ} (x : Fin n → EuclideanSpace4) (i : Fin n) : EuclideanSpace4 :=
  timeReflect (x ⟨n - 1 - i.val, by omega⟩)

/-- A Euclidean configuration `X : Fin n → EuclideanSpace4` has strictly ordered positive
    Euclidean times: $0 < X_0^0 < X_1^0 < \dots < X_{n-1}^0$.
    This guarantees that all points in $X$ and their Osterwalder–Schrader time reflections
    $\theta X$ are pairwise distinct, preventing coincident-point ultraviolet divergences. -/
def StrictlyTimeOrderedPos {n : ℕ} (X : Fin n → EuclideanSpace4) : Prop :=
  (∀ i : Fin n, 0 < toCoords (X i) 0) ∧
  StrictMono (fun i : Fin n => toCoords (X i) 0)

/-- Shift all points in a Euclidean configuration by Euclidean time $t \ge 0$ and spatial vector $\mathbf{a} \in \mathbb{R}^3$:
    $X_i \mapsto X_i + (t, \mathbf{a})$. -/
def euclideanShift {n : ℕ} (t : ℝ) (a : MinkowskiSpace) (X : Fin n → EuclideanSpace4) :
    Fin n → EuclideanSpace4 :=
  fun i =>
    let c := toCoords (X i)
    let ca := toCoords a
    vec4 (c 0 + t) (c 1 + ca 1) (c 2 + ca 2) (c 3 + ca 3)

/-- Pairwise disjoint topological support condition for an $n$-tuple of Schwartz test functions on $\mathbb{R}^4$
(testing the zero-time / non-coincident test function space $\mathcal{S}_0(\mathbb{R}^{4n})$ of OS I & II). -/
def DisjointSupports {n : ℕ} (f : Fin n → SchwartzMap EuclideanSpace4 ℂ) : Prop :=
  ∀ i j : Fin n, i ≠ j →
    Disjoint (tsupport (f i : EuclideanSpace4 → ℂ))
             (tsupport (f j : EuclideanSpace4 → ℂ))

/-- Euclidean formulation of 4D Quantum Yang–Mills theory with compact simple gauge group $G$
and curvature polynomial algebra `Curv`, satisfying the corrected Osterwalder–Schrader axioms
(OS I, pp. 88–89; OS II, pp. 282, 287) and Jaffe–Witten §4 short-distance asymptotic freedom. -/
structure OsterwalderSchraderYangMills (G : Type*) [TopologicalSpace G] [Group G]
    [CompactSimpleLieGroup G]
    (Curv : CurvaturePolynomialAlgebra G) where
  /-- Sequence of $n$-point Euclidean Schwinger correlation functions $S_n$ at non-coincident points,
      indexed by local curvature polynomials and Wilson characters (`ObservableLabel G Curv`). -/
  schwinger : (n : ℕ) → (Fin n → ObservableLabel G Curv) → (Fin n → EuclideanSpace4) → ℂ

  /-- Sequence of smeared $n$-point Schwinger tempered distributions $S_n(f_1 \otimes \dots \otimes f_n)$
      on Schwartz test functions $f_i \in \mathcal{S}(\mathbb{R}^4)$. -/
  schwinger_smeared :
    (n : ℕ) → (Fin n → ObservableLabel G Curv) →
    (Fin n → SchwartzMap EuclideanSpace4 ℂ) → ℂ

  /-- Multilinearity: The smeared Schwinger distributions $S_n(f_1 \otimes \dots \otimes f_n)$
      are complex-linear in each test-function coordinate $f_i \in \mathcal{S}(\mathbb{R}^4)$. -/
  schwinger_smeared_linear : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv) (i : Fin n)
    (c1 c2 : ℂ) (f1 f2 : SchwartzMap EuclideanSpace4 ℂ) (rest : Fin n → SchwartzMap EuclideanSpace4 ℂ),
    schwinger_smeared n ops (Function.update rest i (c1 • f1 + c2 • f2)) =
      c1 * schwinger_smeared n ops (Function.update rest i f1) +
      c2 * schwinger_smeared n ops (Function.update rest i f2)

  /-- Regularity Compatibility: On test functions with pairwise disjoint supports,
      the integrand is Bochner-integrable and the smeared distribution `schwinger_smeared`
      agrees with the Lebesgue integral of the non-coincident pointwise correlation function `schwinger`. -/
  schwinger_smeared_integral_compat : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv)
    (f : Fin n → SchwartzMap EuclideanSpace4 ℂ),
    DisjointSupports f →
    Integrable (fun x : Fin n → EuclideanSpace4 =>
      (∏ i : Fin n, (f i : EuclideanSpace4 → ℂ) (x i)) * schwinger n ops x) ∧
    schwinger_smeared n ops f =
      ∫ x : Fin n → EuclideanSpace4, (∏ i : Fin n, (f i : EuclideanSpace4 → ℂ) (x i)) * schwinger n ops x

  /-- Multilinearity in Local Curvature Labels (at non-coincident points): Pointwise Schwinger
      functions $S_n$ are complex-linear in each local curvature polynomial insertion `.localCurv P`,
      ensuring the reconstructed `WightmanCore.smeared_field` is $\mathbb{C}$-linear in `Curv.Poly`. -/
  schwinger_local_linear : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv) (i : Fin n)
    (c1 c2 : ℂ) (P1 P2 : Curv.Poly) (x : Fin n → EuclideanSpace4),
    (∀ j k : Fin n, j ≠ k → x j ≠ x k) →
    schwinger n (Function.update ops i (.localCurv (c1 • P1 + c2 • P2))) x =
      c1 * schwinger n (Function.update ops i (.localCurv P1)) x +
      c2 * schwinger n (Function.update ops i (.localCurv P2)) x

  /-- Multilinearity of Smeared Schwinger Distributions in Local Curvature Labels. -/
  schwinger_smeared_local_linear : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv) (i : Fin n)
    (c1 c2 : ℂ) (P1 P2 : Curv.Poly) (f : Fin n → SchwartzMap EuclideanSpace4 ℂ),
    schwinger_smeared n (Function.update ops i (.localCurv (c1 • P1 + c2 • P2))) f =
      c1 * schwinger_smeared n (Function.update ops i (.localCurv P1)) f +
      c2 * schwinger_smeared n (Function.update ops i (.localCurv P2)) f

  /-- Normalization of the 0-point Schwinger function $S_0 = 1$ -/
  schwinger_zero : ∀ (ops : Fin 0 → ObservableLabel G Curv) (x : Fin 0 → EuclideanSpace4),
    schwinger 0 ops x = 1

  /-- Identity Insertion Reduction (pointwise, non-coincident): inserting `.localCurv 1` reduces
      $S_{n+1}(1, x_0; \text{ops}, x) = S_n(\text{ops}, x)$. -/
  schwinger_local_one : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv)
    (x0 : EuclideanSpace4) (x : Fin n → EuclideanSpace4),
    (∀ i : Fin n, x0 ≠ x i) →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j) →
    schwinger (n + 1) (Fin.cons (.localCurv 1) ops) (Fin.cons x0 x) =
      schwinger n ops x

  /-- Identity Insertion Reduction (smeared, disjoint supports): inserting `.localCurv 1` smeared
      with $f_0 \in \mathcal{S}(\mathbb{R}^4)$ multiplies $S_n$ by $\int f_0$. -/
  schwinger_smeared_local_one : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv)
    (f0 : SchwartzMap EuclideanSpace4 ℂ) (f : Fin n → SchwartzMap EuclideanSpace4 ℂ),
    DisjointSupports (Fin.cons f0 f) →
    schwinger_smeared (n + 1) (Fin.cons (.localCurv 1) ops) (Fin.cons f0 f) =
      (∫ x : EuclideanSpace4, f0 x) * schwinger_smeared n ops f

  /-- (OS0 / E0') Osterwalder–Schrader II Linear Growth & Distributional Regularity Condition
      (OS II, §IV.1, Eq. (IV.3), p. 287):
      For every finite generating family `gen : Fin k → ObservableLabel G Curv` of local curvature
      observables and Wilson characters (or specified generating multiplet), there exist constants
      $\alpha, \beta > 0$ and an integer order $s \in \mathbb{N}$ (depending on the family `gen`,
      but uniform across all correlation orders $n \in \mathbb{N}$) such that across the entire
      $n$-point hierarchy of observables drawn from `gen`:
      1. Every smeared $n$-point Schwinger distribution on non-coincident Schwartz test functions
         is bounded by $\alpha^n (n!)^\beta \prod_{i=1}^n \|f_i\|_s$ (where $\|\cdot\|_s$ is the $s$-th Schwartz seminorm).
      2. Every non-coincident $n$-point function separated by distance $r > 0$ satisfies polynomial growth
         and short-distance singularity bounds of order at most $s \cdot n$ with factorial prefactor $\alpha^n (n!)^\beta$.

      Justification for OS II Reconstruction:
      In Osterwalder & Schrader (OS II, §IV.1, pp. 282, 287), condition (E0') is formulated for a
      specified field or finite field multiplet $\Phi = (\Phi_1, \dots, \Phi_k)$ with uniform constants
      $\alpha, \beta, s$ bounding all correlations formed from that multiplet. In gauge theory, the local
      gauge-invariant observable algebra `Poly` is infinite-dimensional and contains composite operators
      of arbitrarily high scaling dimension and unnormalized multiples. Formulating (E0') for every
      finite generating family `gen` ensures that:
      (i) Rescaling any observable by $c \in \mathbb{C}$ replaces $\alpha$ by $|c| \alpha$, maintaining
          exact multilinear scaling homogeneity $\alpha^n$ without contradiction.
      (ii) Higher-degree composite observables are assigned appropriate regularity orders $s$ and growth
          rates $(\alpha, \beta)$ reflecting their scaling dimensions.
      (iii) By OS II Theorem $E' \to R'$ (p. 287), every finite family of local observables reconstructs
          to operator-valued tempered distributions on $\mathcal{H}$ with dense invariant domain $\mathcal{D}$,
          yielding the complete Wightman quantum field theory. -/
  os0_temperedness :
    ∀ (k : ℕ) (gen : Fin k → ObservableLabel G Curv),
      ∃ (α β : ℝ) (s : ℕ), 0 < α ∧ 0 < β ∧
        (∀ (n : ℕ) (idx : Fin n → Fin k)
           (f : Fin n → SchwartzMap EuclideanSpace4 ℂ),
           DisjointSupports f →
           ‖schwinger_smeared n (fun i => gen (idx i)) f‖ ≤
             (α ^ n) * ((Nat.factorial n : ℝ) ^ β) *
             ∏ i : Fin n, schwartzFullSeminorm s (f i)) ∧
        (∀ (n : ℕ) (idx : Fin n → Fin k)
           (x : Fin n → EuclideanSpace4) (r : ℝ),
           0 < r →
           (∀ i j : Fin n, i ≠ j → r ≤ ‖x i - x j‖) →
           ‖schwinger n (fun i => gen (idx i)) x‖ ≤
             (α ^ n) * ((Nat.factorial n : ℝ) ^ β) *
             (1 + ∑ i : Fin n, ‖x i‖ ^ 2) ^ (s * n) * (1 + (1 / r)) ^ (s * n))

  /-- (OS1 / E1) Euclidean Group $\mathrm{ISO}(4) = \mathbb{R}^4 \rtimes \mathrm{SO}(4)$ Invariance
      on non-coincident configurations $\mathbb{R}^{4n}_\neq$:
      For all orthogonal transformations $R \in \mathrm{SO}(4)$ (acting on `Curv.Poly` via the
      Wick-rotated complexified representation $\tilde{R} = W R W^{-1}$, which preserves `Curv.tr_F_sq`
      identically by `CurvaturePolynomialAlgebra.transform_euclid_tr_F_sq`) and translations $v \in \mathbb{R}^4$. -/
  os1_euclidean_invariance : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv)
    (R : Matrix (Fin 4) (Fin 4) ℝ) (v : EuclideanSpace4) (x : Fin n → EuclideanSpace4),
    R.transpose * R = 1 → Matrix.det R = 1 →
    (∀ i j : Fin n, i ≠ j → x i ≠ x j) →
    schwinger n
      (fun i => match ops i with
        | .localCurv P => .localCurv (Curv.transform R P)
        | .wilsonChar chi => .wilsonChar chi)
      (fun i => euclideanTransform R v (x i)) =
    schwinger n ops x

  /-- Euclidean non-degeneracy of on-shell local curvature fields (Jaffe–Witten §4, p. 6):
      every classical polynomial $P \notin \mathcal{I}_{\mathrm{EOM}}$ (non-zero modulo the
      classical Yang–Mills equations of motion $D^\mu F_{\mu\nu} = 0$) produces a non-vanishing
      positive-time reflected two-point Schwinger function $S_2(P^*, P; \theta x, x) \neq 0$,
      matching `WightmanCore.smeared_field_non_trivial` while allowing off-shell EOM polynomials
      to vanish at separated points by the Schwinger–Dyson equations. -/
  os_field_non_trivial : ∀ (P : Curv.Poly),
    P ∉ Curv.eomIdeal → ∃ x : EuclideanSpace4,
      0 < toCoords x 0 ∧
      schwinger 2 ![.localCurv (Curv.conj P), .localCurv P] ![timeReflect x, x] ≠ 0

  /-- (OS2 / E2) Osterwalder–Schrader Reflection Positivity across Mixed Field Degrees and Labels
      on non-coincident positive-time configurations (OS I, p. 88, E2 & pp. 90–91):
      cross-term pairs between $\Theta X_r$ and $X_s$ are automatically distinct since $x_0 < 0 < y_0$. -/
  os2_reflection_positivity :
    ∀ (m : ℕ)
      (deg : Fin m → ℕ)
      (ops : (r : Fin m) → Fin (deg r) → ObservableLabel G Curv)
      (X : (r : Fin m) → Fin (deg r) → EuclideanSpace4)
      (c : Fin m → ℂ),
      (∀ (r : Fin m) (i : Fin (deg r)), 0 < toCoords (X r i) 0) →
      (∀ (r : Fin m) (i j : Fin (deg r)), i ≠ j → X r i ≠ X r j) →
      0 ≤ (∑ r : Fin m, ∑ s : Fin m,
        starRingEnd ℂ (c r) * (c s) *
          schwinger (deg r + deg s)
            (safeReflectConcatLabels (ops r) (ops s))
            (safeReflectConcatMixed (X r) (X s))).re

  /-- (OS3 / E3) Permutation Symmetry under the symmetric group $\mathfrak{S}_n$
      on non-coincident configurations $\mathbb{R}^{4n}_\neq$. -/
  os3_permutation_symmetry : ∀ (n : ℕ) (σ : Equiv.Perm (Fin n))
    (ops : Fin n → ObservableLabel G Curv) (x : Fin n → EuclideanSpace4),
    (∀ i j : Fin n, i ≠ j → x i ≠ x j) →
    schwinger n (ops ∘ σ) (x ∘ σ) = schwinger n ops x

  /-- Physical Euclidean exponential clustering rate (mass gap) $m > 0$ -/
  mass_rate : ℝ
  mass_rate_pos : 0 < mass_rate

  /-- (OS4 / E4) Full Multi-Field Exponential Clustering across All Degrees and Labels
      on non-coincident positive-time configurations (OS I, p. 89, Eq. (3.1) & mass-gap remark):
      For **all** degrees $n, m \in \mathbb{N}$, **all** observable label tuples $\mathrm{ops}_1, \mathrm{ops}_2$,
      **all** pairwise-distinct positive-time configurations $X \in (\mathbb{R}^4_+)^n$ and $Y \in (\mathbb{R}^4_+)^m$,
      and **all** unit Euclidean translation directions $a \in \mathbb{R}^4$ with $a^0 \ge 0$ and $\|a\| = 1$,
      the truncated correlation $S_{n+m}(\Theta X^\star, T_{\lambda a} Y) - S_n(\Theta X^\star) S_m(Y)$
      decays exponentially at rate `mass_rate` as $\lambda \to \infty$.
      Note: `reverseConjLabels` and `reverseReflectConfig` already apply the reflection-conjugation
      $\Theta X^\star$, so no additional outer complex conjugation is applied. -/
  os4_exponential_clustering :
    ∀ (n m : ℕ)
      (ops1 : Fin n → ObservableLabel G Curv)
      (ops2 : Fin m → ObservableLabel G Curv)
      (X : Fin n → EuclideanSpace4)
      (Y : Fin m → EuclideanSpace4)
      (a : EuclideanSpace4),
      (∀ i : Fin n, 0 < toCoords (X i) 0) →
      (∀ j : Fin m, 0 < toCoords (Y j) 0) →
      (∀ i j : Fin n, i ≠ j → X i ≠ X j) →
      (∀ i j : Fin m, i ≠ j → Y i ≠ Y j) →
      0 ≤ toCoords a 0 → ‖a‖ = 1 →
      ∃ C : ℝ, 0 ≤ C ∧
        ∀ (scale : ℝ), 0 ≤ scale →
          ‖schwinger (n + m)
            (safeReflectConcatLabels ops1 ops2)
            (safeReflectConcatMixed X (translateConfig (scale • a) Y)) -
           schwinger n (reverseConjLabels ops1) (reverseReflectConfig X) *
             schwinger m ops2 Y‖ ≤
          C * Real.exp (-mass_rate * scale)

  /-- Continuity of pointwise $n$-point Schwinger functions on non-coincident Euclidean configurations
      (OS I/II: real-analyticity of Schwinger functions away from coincident points). -/
  schwinger_continuousOn : ∀ (n : ℕ) (ops : Fin n → ObservableLabel G Curv),
    ContinuousOn (schwinger n ops)
      { x : Fin n → EuclideanSpace4 | ∀ i j : Fin n, i ≠ j → x i ≠ x j }

  /-- Euclidean Short-Distance Asymptotic Freedom for the Scalar Gluonium Density
      $\mathrm{Tr}(F_{\mu\nu} F^{\mu\nu})$ (Jaffe–Witten §4, p. 6):
      Scoped specifically to the unique dimension-4 CP-even scalar `Curv.tr_F_sq` (eliminating both
      non-scalar tensor anisotropy and higher-dimension RG operator mixing). The connected Euclidean
      2-point Schwinger function at short distance $\lambda x$ ($\lambda \to 0^+$) exhibits the
      asymptotic-freedom scaling $\lambda^{-2d} (-\log \lambda)^{-\gamma}$ ($d = 4$, $\gamma = 2$)
      governed by $b_0 > 0$. -/
  os_short_distance_asymptotic_freedom :
    ∀ (x : EuclideanSpace4),
      x ≠ 0 →
      let P := Curv.tr_F_sq
      let d := Curv.classicalDim P
      let γ := Curv.anomalous_exponent P
      let c_P := Curv.uv_two_point_coeff P
      let opP : ObservableLabel G Curv := .localCurv P
      let opP_conj : ObservableLabel G Curv := .localCurv (Curv.conj P)
      Filter.Tendsto
        (fun (scale : ℝ) =>
          (scale ^ (2 * d)) * ((-Real.log scale) ^ γ) *
          (schwinger 2 ![opP_conj, opP] ![scale • x, 0] -
            schwinger 1 ![opP_conj] ![scale • x] * schwinger 1 ![opP] ![0]).re)
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (c_P / (‖x‖ ^ (2 * d))))

/-- **Osterwalder–Schrader Reconstruction Theorem** (OS I, 1973; OS II, 1975, pp. 282, 287):
Any Euclidean Yang–Mills theory `os : OsterwalderSchraderYangMills G Curv` satisfying the
uniform linear growth condition ($\text{E}0'$), multilinearity, Euclidean invariance (E1), mixed-degree reflection
positivity (E2), permutation symmetry (E3), full exponential clustering (E4) with rate `os.mass_rate`,
and short-distance asymptotic freedom of `Curv.tr_F_sq` reconstructs a relativistic `WightmanCore G ℋ Curv`
equipped with a self-adjoint Euclidean contraction semigroup `euclidean_contraction` ($e^{-tH}$) and
a positive-time embedding `os_embed` satisfying the six canonical OS II conditions:
1. OS Gram identity on strictly time-ordered positive configurations:
   $\langle \mathrm{embed}(X), \mathrm{embed}(Y) \rangle = S_{n+m}(\Theta X^\star, Y)$,
2. Vacuum identification: $\mathrm{embed}(0, \text{ops}_0, X_0) = \Omega$,
3. Density: the complex linear span of strictly time-ordered positive configurations is dense in $\mathcal{H}$,
4. Contraction semigroup & spatial translation intertwining:
   $\mathrm{embed}(X + (t, \mathbf{a})) = e^{-tH} U(0, \mathbf{a}) \mathrm{embed}(X)$ for all $t \ge 0$,
5. Field insertion compatibility (OS II, p. 287): prepending a field insertion $(P, (t, \mathbf{a}))$
   at Euclidean time $t > 0$ (and shifting $Y$ in Euclidean time by $t$ only) equals evolving by
   $e^{-tH}$ and evaluating the reconstructed sesquilinear field form `theory.local_field_form P a`,
   which is linked to `theory.smeared_field` via test-function integration,
6. Hamiltonian spectral gap on $(\mathbb{C}\Omega)^\perp$ bounded below by `os.mass_rate` ($\Delta \ge m > 0$).

Note: This theorem is intentionally scoped to `WightmanCore` (rather than the full
`WightmanQuantumYangMills` extension) because `OsterwalderSchraderYangMills` does not carry
separate Euclidean axioms for the decoupled quantum stress-energy tensor, the OPE, or Wilson loops.
Moreover, `os_embed` and clauses `[1]`–`[5]` are scoped to local curvature polynomials `Curv.Poly`
(embedded via `ObservableLabel.localCurv`) rather than all of `ObservableLabel G Curv`: since
`Curv.Poly` embeds into `CoordPoly` over a finite-dimensional Lie algebra, it admits a countable
`ℂ`-spanning set so the reconstructed local-curvature Hilbert space satisfies `[SeparableSpace ℋ]`,
whereas `ObservableLabel.wilsonChar` ranges over arbitrary `ClassFunction G` with no continuity or
countability constraint and otherwise admits uncountably many mutually orthogonal sectors. -/
@[category research solved, AMS 81]
theorem osterwalder_schrader_reconstruction
    {G : Type*} [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G]
    {Curv : CurvaturePolynomialAlgebra G}
    (os : OsterwalderSchraderYangMills G Curv) :
    ∃ (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanCore G ℋ Curv)
      (euclidean_contraction : ℝ → (ℋ →L[ℂ] ℋ))
      (euclidean_contraction_dom : ℝ → theory.domain → theory.domain)
      (os_embed : (n : ℕ) → (Fin n → Curv.Poly) →
        (Fin n → EuclideanSpace4) → theory.domain),
      (∀ (t : ℝ) (ψ : theory.domain),
         (euclidean_contraction_dom t ψ : ℋ) = euclidean_contraction t (ψ : ℋ)) ∧
      (euclidean_contraction 0 = ContinuousLinearMap.id ℂ ℋ) ∧
      (∀ (t1 t2 : ℝ), 0 ≤ t1 → 0 ≤ t2 →
         euclidean_contraction (t1 + t2) =
           (euclidean_contraction t1).comp (euclidean_contraction t2)) ∧
      (∀ ψ : theory.domain,
         HasDerivWithinAt (fun t : ℝ => euclidean_contraction t (ψ : ℋ))
           (- theory.Hamiltonian ψ) (Set.Ici 0) 0) ∧
      -- [1] OS Gram Identity on strictly time-ordered positive local curvature configurations
      (∀ (n m : ℕ) (ops1 : Fin n → Curv.Poly)
         (ops2 : Fin m → Curv.Poly)
         (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4),
         StrictlyTimeOrderedPos X →
         StrictlyTimeOrderedPos Y →
         inner ℂ (os_embed n ops1 X : ℋ) (os_embed m ops2 Y : ℋ) =
           os.schwinger (n + m)
             (safeReflectConcatLabels (fun i => .localCurv (ops1 i)) (fun j => .localCurv (ops2 j)))
             (safeReflectConcatMixed X Y)) ∧
      -- [2] Vacuum Identification: 0-point configuration maps to the vacuum Ω
      (∀ (ops0 : Fin 0 → Curv.Poly) (X0 : Fin 0 → EuclideanSpace4),
         (os_embed 0 ops0 X0 : ℋ) = theory.vacuum) ∧
      -- [3] Cyclicity / Density: linear span of strictly time-ordered local curvature configurations is dense in ℋ
      Dense (Submodule.span ℂ
        { ψ : ℋ | ∃ (n : ℕ) (ops : Fin n → Curv.Poly)
          (X : Fin n → EuclideanSpace4),
          StrictlyTimeOrderedPos X ∧ ψ = (os_embed n ops X : ℋ) } : Set ℋ) ∧
      -- [4] Contraction Semigroup & Spatial Translation Intertwining
      (∀ (n : ℕ) (ops : Fin n → Curv.Poly)
         (X : Fin n → EuclideanSpace4) (t : ℝ) (a : MinkowskiSpace),
         StrictlyTimeOrderedPos X → 0 ≤ t → toCoords a 0 = 0 →
         (os_embed n ops (euclideanShift t a X) : ℋ) =
           euclidean_contraction t
             (theory.poincare_rep (PoincareGroup.ofTranslation a) (os_embed n ops X : ℋ))) ∧
      -- [5] Field Insertion Compatibility (OS II, p. 287) via reconstructed sesquilinear form
      (∀ (n m : ℕ) (ops1 : Fin n → Curv.Poly)
         (ops2 : Fin m → Curv.Poly)
         (X : Fin n → EuclideanSpace4) (Y : Fin m → EuclideanSpace4)
         (P : Curv.Poly) (t : ℝ) (a : MinkowskiSpace),
         StrictlyTimeOrderedPos X → StrictlyTimeOrderedPos Y → 0 < t → toCoords a 0 = 0 →
         inner ℂ (os_embed n ops1 X : ℋ)
           (os_embed (m + 1) (Fin.cons P ops2)
             (Fin.cons (vec4 t (toCoords a 1) (toCoords a 2) (toCoords a 3)) (euclideanShift t 0 Y)) : ℋ) =
         theory.local_field_form P a
           (euclidean_contraction_dom t (os_embed n ops1 X))
           (os_embed m ops2 Y)) ∧
      -- [6] Spectral Gap bounded below by Euclidean clustering rate
      (∀ ψ : theory.domain,
        inner ℂ theory.vacuum (ψ : ℋ) = (0 : ℂ) →
        os.mass_rate * ‖(ψ : ℋ)‖ ≤ ‖theory.Hamiltonian ψ‖) ∧
      HasMassGapCore G ℋ theory := by
  sorry

/- ### 6. The Official Clay Millennium Prize Problem Statement -/

/-- **Clay Millennium Prize Problem: 4D Yang–Mills Existence and Mass Gap**
(Arthur Jaffe & Edward Witten, 2000, Section 4, p. 6)

For any compact simple Lie group $G$, there exists a classical gauge-invariant curvature
polynomial algebra `Curv : CurvaturePolynomialAlgebra G` and a non-trivial four-dimensional
quantum Yang–Mills theory on $\mathbb{R}^{1,3}$ satisfying the Wightman axioms, admitting
local quantum field operators in correspondence with gauge-invariant polynomials in the
curvature $F$ and its covariant derivatives with short-distance correlations governed by
asymptotic freedom ($b_0 = \frac{11 C_2(G)}{48\pi^2} > 0$) and perturbative renormalization,
and possessing a strictly positive mass gap $\Delta > 0$. -/
@[category research open, AMS 81]
theorem yang_mills_existence_and_mass_gap
    (G : Type*) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G] :
    ∃ (Curv : CurvaturePolynomialAlgebra G)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills G ℋ Curv),
      HasMassGap G ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(N)$ for any $N \ge 2$ -/
@[category research open, AMS 81]
theorem yang_mills_sun_mass_gap (N : ℕ) [Fact (2 ≤ N)] :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      Curv.casimir_adjoint = N ∧
      HasMassGap (SUN N) ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(2)$ Pure Yang–Mills Gauge Theory -/
@[category research open, AMS 81]
theorem yang_mills_su2_mass_gap :
    ∃ (Curv : CurvaturePolynomialAlgebra SU2)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills SU2 ℋ Curv),
      Curv.casimir_adjoint = 2 ∧
      HasMassGap SU2 ℋ theory := by
  sorry

/-- Canonical Specialization to $\mathrm{SU}(3)$ (Quantum Chromodynamics Gluon Sector) -/
@[category research open, AMS 81]
theorem yang_mills_su3_mass_gap :
    ∃ (Curv : CurvaturePolynomialAlgebra SU3)
      (ℋ : Type*) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills SU3 ℋ Curv),
      Curv.casimir_adjoint = 3 ∧
      HasMassGap SU3 ℋ theory := by
  sorry

/-- Weak specialization of universal existence to $\mathrm{SU}(N)$:
    proves `HasMassGap (SUN N) ℋ theory` **without** the `Curv.casimir_adjoint = N` conjunct of
    `yang_mills_sun_mass_gap` (which additionally requires proving Casimir uniqueness for $\mathrm{SU}(N)$),
    and restricts the gauge group universe to `G : Type` (matching `SUN N`) while keeping `ℋ : Type u`
    universe-polymorphic. -/
@[category API, AMS 81]
theorem yang_mills_sun_mass_gap_weak_of_universal.{u} (N : ℕ) [Fact (2 ≤ N)]
    (h_univ : ∀ (G : Type) [TopologicalSpace G] [Group G] [CompactSimpleLieGroup G],
      ∃ (Curv : CurvaturePolynomialAlgebra G)
        (ℋ : Type u) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
        (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
        (theory : WightmanQuantumYangMills G ℋ Curv),
        HasMassGap G ℋ theory) :
    ∃ (Curv : CurvaturePolynomialAlgebra (SUN N))
      (ℋ : Type u) (_ : NormedAddCommGroup ℋ) (_ : InnerProductSpace ℂ ℋ)
      (_ : CompleteSpace ℋ) (_ : SeparableSpace ℋ)
      (theory : WightmanQuantumYangMills (SUN N) ℋ Curv),
      HasMassGap (SUN N) ℋ theory :=
  h_univ (SUN N)

end YangMills
