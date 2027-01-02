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
# Open Quantum Problem 12: Bell inequalities for long range vacuum correlations

**Problem:** It is well known (Summers and Werner 1985) that vacuum fluctuations of a relativistic
quantum field maximally violate the CHSH–Bell inequalities for suitable spacelike separated
observables, and that this violation goes to zero as the two localization regions are moved apart.
Decide whether some (necessarily small) violation of the CHSH–Bell inequalities is possible for
regions arbitrarily far apart. For definiteness, consider a massive scalar free relativistic Bose
field.

In algebraic quantum field theory (AQFT), to each spacetime region $O \subseteq \mathbb{R}^{1,3}$
one associates a local von Neumann algebra $\mathcal{A}(O)$ acting on the field Hilbert space $H$,
such that algebras of spacelike separated regions commute. Given a state vector $\Omega \in H$
and two commuting von Neumann algebras $\mathcal{A}, \mathcal{B}$, the maximal CHSH–Bell
correlation parameter is
$$\beta(\Omega; \mathcal{A}, \mathcal{B}) := \frac{1}{2} \sup
  \bigl|\langle \Omega, (A_1(B_1 + B_2) + A_2(B_1 - B_2))\Omega\rangle\bigr|,$$
where the supremum ranges over self-adjoint contractions $A_1, A_2 \in \mathcal{A}$ and
$B_1, B_2 \in \mathcal{B}$. Every product state satisfies $\beta = 1$ (classical CHSH bound),
while every pair of commuting von Neumann algebras satisfies $\beta \le \sqrt{2}$ (Tsirelson's
bound). A strict inequality $\beta > 1$ witnesses a violation of the CHSH inequality.

For definiteness, we specify the massive free neutral scalar Bose field of mass $m > 0$ on
$3+1$-dimensional Minkowski spacetime via its canonical Weyl CCR algebra and quasifree Fock vacuum
state $\Omega$, uniquely determined up to unitary equivalence by the mass-$m$ Wightman two-point
functional
$$W_m(f, g) = \frac{1}{(2\pi)^3} \int_{\mathbb{R}^3}
  \overline{\widehat{f}_m(\vec{p})}\,\widehat{g}_m(\vec{p})\,\frac{d^3 p}{2\omega_m(\vec{p})},
  \qquad \omega_m(\vec{p}) = \sqrt{m^2 + \|\vec{p}\|^2},$$
with local von Neumann algebras $\mathcal{A}(O) = \{W(f) : \operatorname{supp} f \subseteq O\}''$.

Background:
- Summers and Werner (1985, 1987) showed that the vacuum of the free scalar field maximally
  violates the CHSH inequality ($\beta = \sqrt{2}$) for tangent wedges and that the violation
  decays exponentially to $0$ (i.e. $\beta \to 1$) with the spacelike separation distance in the
  massive case.
- Halvorson and Clifton (2000) proved that the vacuum is non-separable across arbitrary spacelike
  separations.
- Verch and Werner (2005) proved that an operator-algebraic analogue of the positive partial
  transpose (PPT) condition fails for arbitrary regions at any distance.
- Whether $\beta(\Omega; \mathcal{A}(O), \mathcal{A}(O + L e_1)) > 1$ persists at arbitrarily
  large spacelike separation $L$ remains open.

*References:*
- Open Quantum Problems, Problem 12:
  <https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-for-long-range-vacuum-correlations>
- Open Quantum Problems master list:
  <https://oqp.iqoqi.oeaw.ac.at/open-quantum-problems>
- Formal Conjectures issue #3418:
  <https://github.com/google-deepmind/formal-conjectures/issues/3418>
- O. Krüger and R. F. Werner, *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005), Problem 12.
- S. J. Summers and R. F. Werner, *The vacuum violates Bell's inequalities*,
  Phys. Lett. A 110, 257–259 (1985).
- H. Halvorson and R. Clifton, *Generic Bell correlation between arbitrary local algebras in
  quantum field theory*, J. Math. Phys. 41, 1711–1717 (2000),
  [arXiv:math-ph/9909013](https://arxiv.org/abs/math-ph/9909013).
- R. Verch and R. F. Werner, *Distillability and positivity of partial transposes in general
  quantum field systems*, Rev. Math. Phys. 17, 545–576 (2005),
  [arXiv:quant-ph/0403089](https://arxiv.org/abs/quant-ph/0403089).
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder Pointwise

namespace OpenQuantumProblem12

/-! ### Minkowski spacetime and causal structure -/

/-- Four-dimensional Minkowski spacetime $\mathbb{R}^{1,3}$, with coordinate `0` representing time
and coordinates `1, 2, 3` representing space. -/
abbrev MinkowskiSpace : Type := Fin 4 → ℝ

/-- Three-dimensional spatial momentum space $\mathbb{R}^3$. -/
abbrev MomentumSpace : Type := Fin 3 → ℝ

/-- The Minkowski bilinear form $\langle x, y \rangle_M = x_0 y_0 - x_1 y_1 - x_2 y_2 - x_3 y_3$
in mostly-minus signature $(+, -, -, -)$. -/
def minkowskiInner (x y : MinkowskiSpace) : ℝ :=
  x 0 * y 0 - x 1 * y 1 - x 2 * y 2 - x 3 * y 3

/-- The Minkowski quadratic form $\langle x, x \rangle_M = x_0^2 - x_1^2 - x_2^2 - x_3^2$. -/
def minkowskiNormSq (x : MinkowskiSpace) : ℝ :=
  minkowskiInner x x

/-- Two points $x, y \in \mathbb{R}^{1,3}$ are spacelike separated if
$\langle x - y, x - y \rangle_M < 0$. -/
def SpacelikeSeparatedPoint (x y : MinkowskiSpace) : Prop :=
  minkowskiNormSq (x - y) < 0

/-- Two spacetime regions $O_1, O_2 \subseteq \mathbb{R}^{1,3}$ are spacelike separated if every
point of $O_1$ is spacelike separated from every point of $O_2$. -/
def SpacelikeSeparated (O₁ O₂ : Set MinkowskiSpace) : Prop :=
  ∀ x ∈ O₁, ∀ y ∈ O₂, SpacelikeSeparatedPoint x y

/-- Two spacetime regions have proper spacelike separation at least $L$ if
$\langle x - y, x - y \rangle_M \le -L^2$ for all $x \in O_1$ and $y \in O_2$. -/
def SpacelikeDistanceAtLeast (L : ℝ) (O₁ O₂ : Set MinkowskiSpace) : Prop :=
  ∀ x ∈ O₁, ∀ y ∈ O₂, minkowskiNormSq (x - y) ≤ -(L ^ 2)

/-- A vector $x \in \mathbb{R}^{1,3}$ is strictly future timelike if $x_0 > 0$ and
$\langle x, x \rangle_M > 0$. -/
def FutureTimelike (x : MinkowskiSpace) : Prop :=
  0 < x 0 ∧ 0 < minkowskiNormSq x

/-- The open double cone (causal diamond) between $a$ and $b$: all points strictly in the future
of $a$ and strictly in the past of $b$. -/
def doubleCone (a b : MinkowskiSpace) : Set MinkowskiSpace :=
  {x | FutureTimelike (x - a) ∧ FutureTimelike (b - x)}

/-- The unit spatial translation vector $e_1 = (0, 1, 0, 0)$ along the first spatial axis. -/
def spatialUnit : MinkowskiSpace :=
  fun i => if i = 1 then 1 else 0

/-- Translate a spacetime region $O$ by a spacetime vector $v$. -/
def translateRegion (v : MinkowskiSpace) (O : Set MinkowskiSpace) : Set MinkowskiSpace :=
  (fun x => x + v) '' O

@[category API, AMS 81]
theorem minkowskiInner_symm (x y : MinkowskiSpace) :
    minkowskiInner x y = minkowskiInner y x := by
  unfold minkowskiInner
  ring

@[category API, AMS 81]
theorem minkowskiNormSq_neg (x : MinkowskiSpace) :
    minkowskiNormSq (-x) = minkowskiNormSq x := by
  unfold minkowskiNormSq minkowskiInner
  simp only [Pi.neg_apply]
  ring

@[category API, AMS 81]
theorem spacelikeSeparatedPoint_symm {x y : MinkowskiSpace}
    (h : SpacelikeSeparatedPoint x y) : SpacelikeSeparatedPoint y x := by
  unfold SpacelikeSeparatedPoint at *
  rw [show y - x = -(x - y) by abel, minkowskiNormSq_neg]
  exact h

@[category API, AMS 81]
theorem spacelikeSeparated_symm {O₁ O₂ : Set MinkowskiSpace}
    (h : SpacelikeSeparated O₁ O₂) : SpacelikeSeparated O₂ O₁ :=
  fun y hy x hx => spacelikeSeparatedPoint_symm (h x hx y hy)

@[category API, AMS 81]
theorem spacelikeSeparated_mono {O₁ O₁' O₂ O₂' : Set MinkowskiSpace}
    (h₁ : O₁ ⊆ O₁') (h₂ : O₂ ⊆ O₂') (h : SpacelikeSeparated O₁' O₂') :
    SpacelikeSeparated O₁ O₂ :=
  fun x hx y hy => h x (h₁ hx) y (h₂ hy)

/-- Any bounded region becomes spacelike separated from its spatial translate $O + L e_1$ for
all sufficiently large $L$. -/
@[category test, AMS 81]
theorem spacelikeSeparated_translate_of_isBounded {O : Set MinkowskiSpace}
    (hO : Bornology.IsBounded O) :
    ∃ L₀ : ℝ, ∀ L ≥ L₀, SpacelikeSeparated O (translateRegion (L • spatialUnit) O) := by
  rw [Metric.isBounded_iff_subset_closedBall 0] at hO
  obtain ⟨R, hR⟩ := hO
  refine ⟨max 0 (4 * max R 0) + 1, fun L hL x hx y' hy' => ?_⟩
  rcases hy' with ⟨y, hy, rfl⟩
  have hxR : ‖x‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hx)).trans (le_max_left R 0)
  have hyR : ‖y‖ ≤ max R 0 := (mem_closedBall_zero_iff.mp (hR hy)).trans (le_max_left R 0)
  have hcoord : ∀ (z : MinkowskiSpace) (i : Fin 4), |z i| ≤ ‖z‖ := fun z i =>
    (Real.norm_eq_abs (z i)).symm ▸ norm_le_pi_norm z i
  have h0 : |x 0 - y 0| ≤ 2 * max R 0 := by
    have := abs_sub (x 0) (y 0)
    linarith [hcoord x 0, hcoord y 0]
  have h1 : |x 1 - y 1| ≤ 2 * max R 0 := by
    have := abs_sub (x 1) (y 1)
    linarith [hcoord x 1, hcoord y 1]
  have hR0 : 0 ≤ max R 0 := le_max_right R 0
  have hLgt : 4 * max R 0 < L := by
    linarith [le_max_right 0 (4 * max R 0)]
  unfold SpacelikeSeparatedPoint minkowskiNormSq minkowskiInner
  simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, spatialUnit,
    Fin.isValue, show (0 : Fin 4) ≠ 1 by decide, show (2 : Fin 4) ≠ 1 by decide,
    show (3 : Fin 4) ≠ 1 by decide, ↓reduceIte, mul_zero, add_zero, mul_one]
  have hsq0 : (x 0 - y 0) ^ 2 ≤ (2 * max R 0) ^ 2 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg (x 0 - y 0)]
  have hsub1 : x 1 - (y 1 + L) ≤ -(L - 2 * max R 0) := by
    linarith [(abs_le.mp h1).2]
  have hsq1 : (L - 2 * max R 0) ^ 2 ≤ (x 1 - (y 1 + L)) ^ 2 := by
    nlinarith
  have hsq2 : 0 ≤ (x 2 - y 2) * (x 2 - y 2) := mul_self_nonneg _
  have hsq3 : 0 ≤ (x 3 - y 3) * (x 3 - y 3) := mul_self_nonneg _
  nlinarith

/-- Every double cone $D(a, b)$ with $b - a$ strictly future timelike is nonempty (it contains the
midpoint $(a + b) / 2$). -/
@[category test, AMS 81]
theorem doubleCone_nonempty {a b : MinkowskiSpace} (hab : FutureTimelike (b - a)) :
    (doubleCone a b).Nonempty := by
  refine ⟨((2 : ℝ)⁻¹) • (a + b), ?_⟩
  have h1 : ((2 : ℝ)⁻¹) • (a + b) - a = ((2 : ℝ)⁻¹) • (b - a) := by
    ext i; simp; ring
  have h2 : b - ((2 : ℝ)⁻¹) • (a + b) = ((2 : ℝ)⁻¹) • (b - a) := by
    ext i; simp; ring
  have hft : FutureTimelike (((2 : ℝ)⁻¹) • (b - a)) := by
    refine ⟨?_, ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul]
      have h0 : 0 < (b - a) 0 := hab.1
      positivity
    · unfold minkowskiNormSq minkowskiInner
      simp only [Pi.smul_apply, smul_eq_mul]
      have hpos : 0 < minkowskiNormSq (b - a) := hab.2
      unfold minkowskiNormSq minkowskiInner at hpos
      nlinarith
  exact ⟨h1 ▸ hft, h2 ▸ hft⟩

/-- Every double cone $D(a, b)$ is an open subset of Minkowski spacetime. -/
@[category test, AMS 81]
theorem doubleCone_isOpen (a b : MinkowskiSpace) : IsOpen (doubleCone a b) := by
  have hcont_norm : Continuous minkowskiNormSq := by
    unfold minkowskiNormSq minkowskiInner
    fun_prop
  have hft_open : IsOpen {x : MinkowskiSpace | FutureTimelike x} := by
    have h1 : IsOpen {x : MinkowskiSpace | (0 : ℝ) < x 0} :=
      isOpen_lt continuous_const (continuous_apply 0)
    have h2 : IsOpen {x : MinkowskiSpace | (0 : ℝ) < minkowskiNormSq x} :=
      isOpen_lt continuous_const hcont_norm
    exact h1.inter h2
  have heq : doubleCone a b =
      (fun x => x - a) ⁻¹' {x | FutureTimelike x} ∩
      (fun x => b - x) ⁻¹' {x | FutureTimelike x} := rfl
  rw [heq]
  exact (hft_open.preimage (continuous_id.sub continuous_const)).inter
    (hft_open.preimage (continuous_const.sub continuous_id))

/-- Every double cone $D(a, b)$ is bounded in Minkowski spacetime. -/
@[category test, AMS 81]
theorem doubleCone_isBounded (a b : MinkowskiSpace) : Bornology.IsBounded (doubleCone a b) := by
  rw [Metric.isBounded_iff_subset_closedBall a]
  refine ⟨max 0 (b 0 - a 0), fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_eq_norm, pi_norm_le_iff_of_nonneg (le_max_left 0 _)]
  have h0a : 0 < x 0 - a 0 := hx.1.1
  have h0b : 0 < b 0 - x 0 := hx.2.1
  have hna : 0 < minkowskiNormSq (x - a) := hx.1.2
  unfold minkowskiNormSq minkowskiInner at hna
  simp only [Pi.sub_apply] at hna
  have hbound : x 0 - a 0 ≤ max 0 (b 0 - a 0) := le_trans (by linarith) (le_max_right 0 _)
  intro i
  rw [Pi.sub_apply, Real.norm_eq_abs]
  fin_cases i
  · dsimp only [Fin.zero_eta, Fin.isValue]
    rw [abs_of_pos h0a]
    exact hbound
  · dsimp only [Fin.mk_one, Fin.isValue]
    have : (x 1 - a 1) ^ 2 ≤ (x 0 - a 0) ^ 2 := by
      nlinarith [mul_self_nonneg (x 2 - a 2), mul_self_nonneg (x 3 - a 3)]
    have habs : |x 1 - a 1| ≤ x 0 - a 0 := by
      rw [← abs_of_pos h0a]
      exact sq_le_sq.mp this
    exact habs.trans hbound
  · dsimp only [Fin.reduceFinMk, Fin.isValue]
    have : (x 2 - a 2) ^ 2 ≤ (x 0 - a 0) ^ 2 := by
      nlinarith [mul_self_nonneg (x 1 - a 1), mul_self_nonneg (x 3 - a 3)]
    have habs : |x 2 - a 2| ≤ x 0 - a 0 := by
      rw [← abs_of_pos h0a]
      exact sq_le_sq.mp this
    exact habs.trans hbound
  · dsimp only [Fin.reduceFinMk, Fin.isValue]
    have : (x 3 - a 3) ^ 2 ≤ (x 0 - a 0) ^ 2 := by
      nlinarith [mul_self_nonneg (x 1 - a 1), mul_self_nonneg (x 2 - a 2)]
    have habs : |x 3 - a 3| ≤ x 0 - a 0 := by
      rw [← abs_of_pos h0a]
      exact sq_le_sq.mp this
    exact habs.trans hbound

/-! ### Von Neumann algebras and operator-algebraic CHSH–Bell correlations -/

section OperatorAlgebras

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

/-- The von Neumann algebra generated by a set $S$ of bounded operators on $H$, defined as the
double commutant $(S \cup S^*)''$. -/
noncomputable def vonNeumannGenerate (S : Set (H →L[ℂ] H)) : VonNeumannAlgebra H where
  toStarSubalgebra :=
    StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H))
  centralizer_centralizer' := by
    change Set.centralizer (Set.centralizer
      (StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) :
        Set (H →L[ℂ] H))) =
      (StarSubalgebra.centralizer ℂ (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) :
        Set (H →L[ℂ] H))
    rw [StarSubalgebra.coe_centralizer_centralizer, Set.centralizer_centralizer_centralizer]

@[category API, AMS 46 47]
theorem subset_vonNeumannGenerate (S : Set (H →L[ℂ] H)) :
    S ⊆ (vonNeumannGenerate S : Set (H →L[ℂ] H)) := by
  intro x hx
  change x ∈ (StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))
  rw [StarSubalgebra.coe_centralizer_centralizer]
  exact Set.subset_centralizer_centralizer (Set.mem_union_left _ hx)

@[category API, AMS 46 47]
theorem vonNeumannGenerate_mono {S T : Set (H →L[ℂ] H)} (h : S ⊆ T) :
    vonNeumannGenerate S ≤ vonNeumannGenerate T := by
  intro x hx
  change x ∈ (StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) at hx
  change x ∈ (StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ T : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H))
  rw [StarSubalgebra.coe_centralizer_centralizer] at hx ⊢
  exact Set.centralizer_subset (Set.centralizer_subset
    (Set.union_subset_union h (Set.preimage_mono h))) hx

/-- Two von Neumann algebras on $H$ commute if every operator in the first commutes with every
operator in the second. -/
def CommutingAlgebras (𝒜 ℬ : VonNeumannAlgebra H) : Prop :=
  ∀ A ∈ 𝒜, ∀ B ∈ ℬ, A * B = B * A

/-- If two star-closed generating sets commute elementwise, then the von Neumann algebras they
generate also commute. -/
@[category API, AMS 46 47]
theorem commutingAlgebras_vonNeumannGenerate {S T : Set (H →L[ℂ] H)}
    (hS : ∀ x ∈ S, star x ∈ S) (hT : ∀ y ∈ T, star y ∈ T)
    (hcomm : ∀ x ∈ S, ∀ y ∈ T, x * y = y * x) :
    CommutingAlgebras (vonNeumannGenerate S) (vonNeumannGenerate T) := by
  have hSu : S ∪ star S = S := Set.union_eq_left.mpr fun x hx => by
    simpa using hS (star x) hx
  have hTu : T ∪ star T = T := Set.union_eq_left.mpr fun y hy => by
    simpa using hT (star y) hy
  intro A hA B hB
  change A ∈ (StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ S : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) at hA
  change B ∈ (StarSubalgebra.centralizer ℂ
    (StarSubalgebra.centralizer ℂ T : Set (H →L[ℂ] H)) : Set (H →L[ℂ] H)) at hB
  rw [StarSubalgebra.coe_centralizer_centralizer, hSu] at hA
  rw [StarSubalgebra.coe_centralizer_centralizer, hTu] at hB
  have hTsub : T ⊆ Set.centralizer S := fun y hy x hx => hcomm x hx y hy
  have hA_in : A ∈ Set.centralizer T := Set.centralizer_subset hTsub hA
  exact hB A (fun y hy => hA_in y hy)

/-- A self-adjoint contraction in a von Neumann algebra $\mathcal{M}$: an operator
$A \in \mathcal{M}$ satisfying $A^* = A$ and $\|A\| \le 1$. -/
def IsSelfAdjointContraction (ℳ : VonNeumannAlgebra H) (A : H →L[ℂ] H) : Prop :=
  A ∈ ℳ ∧ IsSelfAdjoint A ∧ ‖A‖ ≤ 1

/-- The CHSH operator $A_1 (B_1 + B_2) + A_2 (B_1 - B_2)$. -/
def chshOp (A₁ A₂ B₁ B₂ : H →L[ℂ] H) : H →L[ℂ] H :=
  A₁ * (B₁ + B₂) + A₂ * (B₁ - B₂)

/-- The real expectation value $\operatorname{Re} \langle \Omega,
(A_1(B_1 + B_2) + A_2(B_1 - B_2)) \Omega \rangle$ of the CHSH operator in state vector $\Omega$.
When $A_i$ and $B_j$ are self-adjoint and commute, the CHSH operator is self-adjoint so its
expectation value is purely real. -/
noncomputable def chshExpectation (Ω : H) (A₁ A₂ B₁ B₂ : H →L[ℂ] H) : ℝ :=
  (⟪Ω, chshOp A₁ A₂ B₁ B₂ Ω⟫_ℂ).re

/-- The maximal CHSH–Bell correlation parameter $\beta(\Omega; \mathcal{A}, \mathcal{B})$ of a
vector state $\Omega$ between two von Neumann algebras $\mathcal{A}, \mathcal{B}$:
$$\beta(\Omega; \mathcal{A}, \mathcal{B}) := \frac{1}{2} \sup \bigl\{ |S(\Omega; A_1, A_2, B_1,
B_2)| : A_1, A_2 \in \mathcal{A}_{\mathrm{sa},\le 1},\; B_1, B_2 \in \mathcal{B}_{\mathrm{sa},\le 1}
\bigr\}.$$ -/
noncomputable def bellCorrelation (Ω : H) (𝒜 ℬ : VonNeumannAlgebra H) : ℝ :=
  (1 / 2 : ℝ) * sSup {r : ℝ | ∃ A₁ A₂ B₁ B₂,
    IsSelfAdjointContraction 𝒜 A₁ ∧ IsSelfAdjointContraction 𝒜 A₂ ∧
    IsSelfAdjointContraction ℬ B₁ ∧ IsSelfAdjointContraction ℬ B₂ ∧
    r = |chshExpectation Ω A₁ A₂ B₁ B₂|}

@[category API, AMS 46 47 81]
theorem isSelfAdjoint_chshOp {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : IsSelfAdjoint A₁) (hA₂ : IsSelfAdjoint A₂)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂)
    (h11 : A₁ * B₁ = B₁ * A₁) (h12 : A₁ * B₂ = B₂ * A₁)
    (h21 : A₂ * B₁ = B₁ * A₂) (h22 : A₂ * B₂ = B₂ * A₂) :
    IsSelfAdjoint (chshOp A₁ A₂ B₁ B₂) := by
  unfold chshOp IsSelfAdjoint at *
  simp only [star_add, star_mul, star_sub, hA₁, hA₂, hB₁, hB₂, mul_add, mul_sub,
    h11, h12, h21, h22]

@[category API, AMS 46 47 81]
theorem chshExpectation_im_eq_zero (Ω : H) {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : IsSelfAdjoint A₁) (hA₂ : IsSelfAdjoint A₂)
    (hB₁ : IsSelfAdjoint B₁) (hB₂ : IsSelfAdjoint B₂)
    (h11 : A₁ * B₁ = B₁ * A₁) (h12 : A₁ * B₂ = B₂ * A₁)
    (h21 : A₂ * B₁ = B₁ * A₂) (h22 : A₂ * B₂ = B₂ * A₂) :
    (⟪Ω, chshOp A₁ A₂ B₁ B₂ Ω⟫_ℂ).im = 0 := by
  have hsa := isSelfAdjoint_chshOp hA₁ hA₂ hB₁ hB₂ h11 h12 h21 h22
  have hconj : starRingEnd ℂ ⟪Ω, chshOp A₁ A₂ B₁ B₂ Ω⟫_ℂ = ⟪Ω, chshOp A₁ A₂ B₁ B₂ Ω⟫_ℂ := by
    rw [inner_conj_symm]
    exact ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mp hsa Ω Ω
  exact Complex.conj_eq_iff_im.mp hconj

@[category API, AMS 46 47 81]
theorem chshSet_bddAbove (Ω : H) (𝒜 ℬ : VonNeumannAlgebra H) :
    BddAbove {r : ℝ | ∃ A₁ A₂ B₁ B₂,
      IsSelfAdjointContraction 𝒜 A₁ ∧ IsSelfAdjointContraction 𝒜 A₂ ∧
      IsSelfAdjointContraction ℬ B₁ ∧ IsSelfAdjointContraction ℬ B₂ ∧
      r = |chshExpectation Ω A₁ A₂ B₁ B₂|} := by
  refine ⟨4 * ‖Ω‖ ^ 2, ?_⟩
  rintro r ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, rfl⟩
  have hop : ‖chshOp A₁ A₂ B₁ B₂‖ ≤ 4 := by
    have h1 := (norm_mul_le A₁ (B₁ + B₂)).trans <| mul_le_mul hA₁.2.2
      ((norm_add_le B₁ B₂).trans (add_le_add hB₁.2.2 hB₂.2.2)) (norm_nonneg _) zero_le_one
    have h2 := (norm_mul_le A₂ (B₁ - B₂)).trans <| mul_le_mul hA₂.2.2
      ((norm_sub_le B₁ B₂).trans (add_le_add hB₁.2.2 hB₂.2.2)) (norm_nonneg _) zero_le_one
    exact (norm_add_le _ _).trans (by linarith)
  have h1 : |chshExpectation Ω A₁ A₂ B₁ B₂| ≤ ‖Ω‖ * ‖chshOp A₁ A₂ B₁ B₂ Ω‖ :=
    (Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)
  have h2 := (ContinuousLinearMap.le_opNorm (chshOp A₁ A₂ B₁ B₂) Ω).trans
    (mul_le_mul_of_nonneg_right hop (norm_nonneg _))
  nlinarith [norm_nonneg Ω]

/-- The maximal CHSH correlation parameter satisfies $\beta(\Omega; \mathcal{A}, \mathcal{B}) \ge 1$
for every unit vector $\Omega$, witnessed by $A_1 = A_2 = B_1 = B_2 = 1$. -/
@[category test, AMS 46 47 81]
theorem one_le_bellCorrelation {Ω : H} (hΩ : ‖Ω‖ = 1) (𝒜 ℬ : VonNeumannAlgebra H) :
    1 ≤ bellCorrelation Ω 𝒜 ℬ := by
  have h1A : IsSelfAdjointContraction 𝒜 (1 : H →L[ℂ] H) :=
    ⟨one_mem 𝒜, IsSelfAdjoint.one _, ContinuousLinearMap.norm_id_le⟩
  have h1B : IsSelfAdjointContraction ℬ (1 : H →L[ℂ] H) :=
    ⟨one_mem ℬ, IsSelfAdjoint.one _, ContinuousLinearMap.norm_id_le⟩
  have hval : |chshExpectation Ω 1 1 1 1| = 2 := by
    unfold chshExpectation chshOp
    have h2 : ((1 : H →L[ℂ] H) * (1 + 1) + 1 * (1 - 1)) Ω = (2 : ℂ) • Ω := by
      simp [two_smul]
    rw [h2, inner_smul_right, inner_self_eq_norm_sq_to_K, hΩ]
    norm_num
  have hmem : (2 : ℝ) ∈ {r : ℝ | ∃ A₁ A₂ B₁ B₂,
      IsSelfAdjointContraction 𝒜 A₁ ∧ IsSelfAdjointContraction 𝒜 A₂ ∧
      IsSelfAdjointContraction ℬ B₁ ∧ IsSelfAdjointContraction ℬ B₂ ∧
      r = |chshExpectation Ω A₁ A₂ B₁ B₂|} :=
    ⟨1, 1, 1, 1, h1A, h1A, h1B, h1B, hval.symm⟩
  unfold bellCorrelation
  linarith [le_csSup (chshSet_bddAbove Ω 𝒜 ℬ) hmem]

/-- The CHSH correlation parameter is monotone with respect to inclusion of local algebras. -/
@[category API, AMS 46 47 81]
theorem bellCorrelation_mono (Ω : H) {𝒜₁ 𝒜₂ ℬ₁ ℬ₂ : VonNeumannAlgebra H}
    (hA : 𝒜₁ ≤ 𝒜₂) (hB : ℬ₁ ≤ ℬ₂) :
    bellCorrelation Ω 𝒜₁ ℬ₁ ≤ bellCorrelation Ω 𝒜₂ ℬ₂ := by
  unfold bellCorrelation
  have h0 (𝒞 : VonNeumannAlgebra H) : IsSelfAdjointContraction 𝒞 0 :=
    ⟨zero_mem _, IsSelfAdjoint.zero _, by simp⟩
  refine mul_le_mul_of_nonneg_left (csSup_le_csSup (chshSet_bddAbove Ω 𝒜₂ ℬ₂)
    ⟨_, 0, 0, 0, 0, h0 _, h0 _, h0 _, h0 _, rfl⟩ ?_) (by norm_num)
  rintro r ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, rfl⟩
  exact ⟨A₁, A₂, B₁, B₂, ⟨hA hA₁.1, hA₁.2⟩, ⟨hA hA₂.1, hA₂.2⟩,
    ⟨hB hB₁.1, hB₁.2⟩, ⟨hB hB₂.1, hB₂.2⟩, rfl⟩

/-- The CHSH correlation parameter is symmetric for commuting von Neumann algebras:
$\beta(\Omega; \mathcal{A}, \mathcal{B}) = \beta(\Omega; \mathcal{B}, \mathcal{A})$. -/
@[category API, AMS 46 47 81]
theorem bellCorrelation_symm (Ω : H) {𝒜 ℬ : VonNeumannAlgebra H}
    (hcomm : CommutingAlgebras 𝒜 ℬ) :
    bellCorrelation Ω 𝒜 ℬ = bellCorrelation Ω ℬ 𝒜 := by
  have hswap : ∀ A₁ A₂ B₁ B₂,
      A₁ ∈ 𝒜 → A₂ ∈ 𝒜 → B₁ ∈ ℬ → B₂ ∈ ℬ →
      chshOp A₁ A₂ B₁ B₂ = chshOp B₁ B₂ A₁ A₂ := by
    intro A₁ A₂ B₁ B₂ hA₁ hA₂ hB₁ hB₂
    unfold chshOp
    simp only [mul_add, mul_sub, hcomm A₁ hA₁ B₁ hB₁, hcomm A₁ hA₁ B₂ hB₂,
      hcomm A₂ hA₂ B₁ hB₁, hcomm A₂ hA₂ B₂ hB₂]
    abel
  unfold bellCorrelation
  congr 1
  congr 1
  ext r
  constructor
  · rintro ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, rfl⟩
    refine ⟨B₁, B₂, A₁, A₂, hB₁, hB₂, hA₁, hA₂, ?_⟩
    unfold chshExpectation
    rw [hswap A₁ A₂ B₁ B₂ hA₁.1 hA₂.1 hB₁.1 hB₂.1]
  · rintro ⟨B₁, B₂, A₁, A₂, hB₁, hB₂, hA₁, hA₂, rfl⟩
    refine ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, ?_⟩
    unfold chshExpectation
    rw [hswap A₁ A₂ B₁ B₂ hA₁.1 hA₂.1 hB₁.1 hB₂.1]

/-- **Classical CHSH bound:** if $\Omega$ is a product state across $(\mathcal{A}, \mathcal{B})$,
meaning $\langle \Omega, A B \Omega \rangle = \langle \Omega, A \Omega \rangle
\langle \Omega, B \Omega \rangle$ for all $A \in \mathcal{A}$ and $B \in \mathcal{B}$, then
$|S(\Omega; A_1, A_2, B_1, B_2)| \le 2$ and hence $\beta(\Omega; \mathcal{A}, \mathcal{B}) = 1$. -/
@[category test, AMS 46 47 81]
theorem bellCorrelation_eq_one_of_product {Ω : H} (hΩ : ‖Ω‖ = 1)
    {𝒜 ℬ : VonNeumannAlgebra H}
    (hprod : ∀ A ∈ 𝒜, ∀ B ∈ ℬ, ⟪Ω, (A * B) Ω⟫_ℂ = ⟪Ω, A Ω⟫_ℂ * ⟪Ω, B Ω⟫_ℂ) :
    bellCorrelation Ω 𝒜 ℬ = 1 := by
  sorry

/-- **Tsirelson's bound (CHSH expectation form):** for any unit vector $\Omega$, self-adjoint
contractions $A_1, A_2$, and contractions $B_1, B_2$ on any Hilbert space,
$|S(\Omega; A_1, A_2, B_1, B_2)| \le 2\sqrt{2}$. -/
@[category API, AMS 46 47 81]
theorem abs_chshExpectation_le_two_sqrt_two {Ω : H} (hΩ : ‖Ω‖ = 1)
    {A₁ A₂ B₁ B₂ : H →L[ℂ] H}
    (hA₁ : IsSelfAdjoint A₁) (hA₂ : IsSelfAdjoint A₂)
    (hA₁n : ‖A₁‖ ≤ 1) (hA₂n : ‖A₂‖ ≤ 1) (hB₁n : ‖B₁‖ ≤ 1) (hB₂n : ‖B₂‖ ≤ 1) :
    |chshExpectation Ω A₁ A₂ B₁ B₂| ≤ 2 * Real.sqrt 2 := by
  sorry

/-- **Tsirelson's bound:** for any unit vector $\Omega$ and von Neumann algebras
$\mathcal{A}, \mathcal{B}$ on any Hilbert space,
$\beta(\Omega; \mathcal{A}, \mathcal{B}) \le \sqrt{2}$. -/
@[category test, AMS 46 47 81]
theorem bellCorrelation_le_sqrt_two {Ω : H} (hΩ : ‖Ω‖ = 1)
    (𝒜 ℬ : VonNeumannAlgebra H) :
    bellCorrelation Ω 𝒜 ℬ ≤ Real.sqrt 2 := by
  unfold bellCorrelation
  have hle : sSup {r : ℝ | ∃ A₁ A₂ B₁ B₂,
      IsSelfAdjointContraction 𝒜 A₁ ∧ IsSelfAdjointContraction 𝒜 A₂ ∧
      IsSelfAdjointContraction ℬ B₁ ∧ IsSelfAdjointContraction ℬ B₂ ∧
      r = |chshExpectation Ω A₁ A₂ B₁ B₂|} ≤ 2 * Real.sqrt 2 := by
    apply csSup_le
    · exact ⟨|chshExpectation Ω 0 0 0 0|, 0, 0, 0, 0,
        ⟨zero_mem _, IsSelfAdjoint.zero _, by simp⟩,
        ⟨zero_mem _, IsSelfAdjoint.zero _, by simp⟩,
        ⟨zero_mem _, IsSelfAdjoint.zero _, by simp⟩,
        ⟨zero_mem _, IsSelfAdjoint.zero _, by simp⟩, rfl⟩
    · rintro r ⟨A₁, A₂, B₁, B₂, hA₁, hA₂, hB₁, hB₂, rfl⟩
      exact abs_chshExpectation_le_two_sqrt_two hΩ hA₁.2.1 hA₂.2.1
        hA₁.2.2 hA₂.2.2 hB₁.2.2 hB₂.2.2
  linarith

/-- **Sharpness of Tsirelson's bound:** on a two-qubit Hilbert space $\mathbb{C}^4$, the Bell
state $\Omega = (|00\rangle + |11\rangle)/\sqrt{2}$ with commuting local Pauli observables achieves
the maximal CHSH violation $S = 2\sqrt{2}$ and $\beta(\Omega; \mathcal{A}, \mathcal{B}) =
\sqrt{2}$. -/
@[category test, AMS 46 47 81]
theorem exists_maximal_chsh_violation :
    ∃ (Ω : EuclideanSpace ℂ (Fin 4)) (𝒜 ℬ : VonNeumannAlgebra (EuclideanSpace ℂ (Fin 4))),
      ‖Ω‖ = 1 ∧ CommutingAlgebras 𝒜 ℬ ∧ bellCorrelation Ω 𝒜 ℬ = Real.sqrt 2 := by
  sorry

end OperatorAlgebras

/-! ### Massive free scalar relativistic Bose field in $3 + 1$ dimensions -/

/-- Smooth ($C^\infty$) real-valued compactly supported test functions on Minkowski spacetime
$\mathbb{R}^{1,3}$. -/
abbrev SpacetimeTestFunction : Type :=
  TestFunction (⊤ : TopologicalSpace.Opens MinkowskiSpace) ℝ (⊤ : ℕ∞)

/-- The relativistic dispersion relation $\omega_m(\vec{p}) = \sqrt{m^2 + \|\vec{p}\|^2}$ for a
particle of mass $m$ and spatial momentum $\vec{p} \in \mathbb{R}^3$. -/
noncomputable def relativisticEnergy (m : ℝ) (p : MomentumSpace) : ℝ :=
  Real.sqrt (m ^ 2 + (p 0) ^ 2 + (p 1) ^ 2 + (p 2) ^ 2)

/-- The positive-frequency on-shell Minkowski Fourier transform of a real test function $f$:
$$\widehat{f}_m(\vec{p}) = \int_{\mathbb{R}^4}
  e^{i(\omega_m(\vec{p}) x_0 - \vec{p}\cdot\vec{x})} f(x)\, dx.$$ -/
noncomputable def onShellFourier (m : ℝ) (f : SpacetimeTestFunction) (p : MomentumSpace) : ℂ :=
  ∫ x : MinkowskiSpace,
    Complex.exp (Complex.I *
      ((relativisticEnergy m p * x 0 - p 0 * x 1 - p 1 * x 2 - p 2 * x 3 : ℝ) : ℂ)) *
    (f x : ℂ)

/-- The mass-$m$ Wightman two-point functional on real test functions $f, g \in C_c^\infty
(\mathbb{R}^4, \mathbb{R})$:
$$W_m(f, g) = \frac{1}{(2\pi)^3} \int_{\mathbb{R}^3}
  \overline{\widehat{f}_m(\vec{p})}\,\widehat{g}_m(\vec{p})\,\frac{d^3 p}{2\omega_m(\vec{p})}.$$
Its real part $\operatorname{Re} W_m(f, g)$ is the vacuum covariance and its imaginary part
$\operatorname{Im} W_m(f, g)$ is the Pauli–Jordan causal symplectic form. -/
noncomputable def wightmanTwoPoint (m : ℝ) (f g : SpacetimeTestFunction) : ℂ :=
  (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ *
    ∫ p : MomentumSpace,
      starRingEnd ℂ (onShellFourier m f p) * onShellFourier m g p *
        ((2 * relativisticEnergy m p : ℝ) : ℂ)⁻¹

@[category API, AMS 46 81]
theorem onShellFourier_zero (m : ℝ) (p : MomentumSpace) :
    onShellFourier m 0 p = 0 := by
  unfold onShellFourier
  simp

@[category API, AMS 46 81]
theorem onShellFourier_neg (m : ℝ) (f : SpacetimeTestFunction) (p : MomentumSpace) :
    onShellFourier m (-f) p = -onShellFourier m f p := by
  unfold onShellFourier
  have h : (fun x : MinkowskiSpace =>
      Complex.exp (Complex.I *
        ((relativisticEnergy m p * x 0 - p 0 * x 1 - p 1 * x 2 - p 2 * x 3 : ℝ) : ℂ)) *
      (((-f : SpacetimeTestFunction) x : ℝ) : ℂ)) =
      fun x => -(Complex.exp (Complex.I *
        ((relativisticEnergy m p * x 0 - p 0 * x 1 - p 1 * x 2 - p 2 * x 3 : ℝ) : ℂ)) *
        (f x : ℂ)) := by
    ext x
    simp
  rw [h, MeasureTheory.integral_neg]

@[category API, AMS 46 81]
theorem wightmanTwoPoint_zero_left (m : ℝ) (g : SpacetimeTestFunction) :
    wightmanTwoPoint m 0 g = 0 := by
  unfold wightmanTwoPoint
  simp [onShellFourier_zero]

@[category API, AMS 46 81]
theorem wightmanTwoPoint_neg_self_im (m : ℝ) (f : SpacetimeTestFunction) :
    (wightmanTwoPoint m (-f) f).im = 0 := by
  unfold wightmanTwoPoint
  set g : MomentumSpace → ℝ := fun p =>
    -(‖onShellFourier m f p‖ ^ 2) * (2 * relativisticEnergy m p)⁻¹
  have hfun : (fun p : MomentumSpace =>
      starRingEnd ℂ (onShellFourier m (-f) p) * onShellFourier m f p *
        ((2 * relativisticEnergy m p : ℝ) : ℂ)⁻¹) =
      fun p : MomentumSpace => (g p : ℂ) := by
    ext p
    simp only [g]
    rw [onShellFourier_neg, map_neg, neg_mul, Complex.conj_mul']
    push_cast
    ring
  rw [hfun]
  have hint : (∫ p : MomentumSpace, (g p : ℂ)) = ((∫ p : MomentumSpace, g p : ℝ) : ℂ) :=
    integral_ofReal (𝕜 := ℂ)
  rw [hint]
  have hcast : (((2 * Real.pi) ^ 3 : ℝ) : ℂ)⁻¹ * ((∫ p : MomentumSpace, g p : ℝ) : ℂ) =
      ((((2 * Real.pi) ^ 3 : ℝ)⁻¹ * ∫ p : MomentumSpace, g p : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [hcast, Complex.ofReal_im]

/--
A Fock-vacuum Weyl representation of the massive free neutral scalar relativistic Bose field of
mass $m > 0$ on $3 + 1$-dimensional Minkowski spacetime.

For each real test function $f \in C_c^\infty(\mathbb{R}^4, \mathbb{R})$, `weyl f` represents the
Weyl unitary $W(f) = e^{i\Phi(f)}$ acting on the Hilbert space `H`. The Weyl CCR relation
`weyl_mul`, adjoint identity `weyl_star`, quasifree vacuum generating functional `vacuum_weyl`,
and cyclicity `vacuum_cyclic` determine $(H, \Omega, W)$ uniquely up to unitary equivalence by
GNS uniqueness.
-/
structure MassiveFreeScalarField (m : ℝ) (hm : 0 < m) where
  /-- The Fock Hilbert space of the free scalar field. -/
  H : Type
  [instNormedAddCommGroup : NormedAddCommGroup H]
  [instInnerProductSpace : InnerProductSpace ℂ H]
  [instCompleteSpace : CompleteSpace H]
  /-- The Fock vacuum vector $\Omega$. -/
  vacuum : H
  /-- The Weyl unitary operators $W(f) = e^{i\Phi(f)}$ smeared with real test functions. -/
  weyl : SpacetimeTestFunction → (H →L[ℂ] H)
  /-- $W(0) = I$. -/
  weyl_zero : weyl 0 = 1
  /-- $W(f)^* = W(-f)$. -/
  weyl_star : ∀ f, star (weyl f) = weyl (-f)
  /-- The Weyl canonical commutation relation
  $W(f) W(g) = \exp(-i \operatorname{Im} W_m(f, g))\, W(f + g)$. -/
  weyl_mul : ∀ f g,
    weyl f * weyl g =
      Complex.exp (-Complex.I * ((wightmanTwoPoint m f g).im : ℂ)) • weyl (f + g)
  /-- The Fock vacuum expectation functional
  $\langle \Omega, W(f)\Omega \rangle = \exp(-\tfrac{1}{2} \operatorname{Re} W_m(f, f))$. -/
  vacuum_weyl : ∀ f,
    ⟪vacuum, weyl f vacuum⟫_ℂ =
      Complex.exp (-((wightmanTwoPoint m f f).re / 2 : ℝ))
  /-- Cyclicity of the vacuum vector $\Omega$ for the Weyl algebra. -/
  vacuum_cyclic :
    (Submodule.span ℂ (Set.range fun f => weyl f vacuum)).topologicalClosure = ⊤

attribute [instance] MassiveFreeScalarField.instNormedAddCommGroup
attribute [instance] MassiveFreeScalarField.instInnerProductSpace
attribute [instance] MassiveFreeScalarField.instCompleteSpace

namespace MassiveFreeScalarField

variable {m : ℝ} {hm : 0 < m}

/-- The local von Neumann algebra $\mathcal{A}(O)$ associated to a spacetime region
$O \subseteq \mathbb{R}^{1,3}$, generated by all Weyl operators $W(f)$ with
$\operatorname{supp} f \subseteq O$. -/
noncomputable def localAlg (F : MassiveFreeScalarField m hm) (O : Set MinkowskiSpace) :
    VonNeumannAlgebra F.H :=
  vonNeumannGenerate {T | ∃ f : SpacetimeTestFunction,
    tsupport (f : MinkowskiSpace → ℝ) ⊆ O ∧ T = F.weyl f}

/-- **Isotony:** larger spacetime regions have larger local von Neumann algebras. -/
@[category API, AMS 46 81]
theorem localAlg_mono (F : MassiveFreeScalarField m hm) {O₁ O₂ : Set MinkowskiSpace}
    (h : O₁ ⊆ O₂) : F.localAlg O₁ ≤ F.localAlg O₂ :=
  vonNeumannGenerate_mono fun _ ⟨f, hf, hT⟩ => ⟨f, hf.trans h, hT⟩

/-- The vacuum vector $\Omega$ has unit norm, deduced from $W(0) = I$ and $W_m(0, 0) = 0$. -/
@[category test, AMS 46 81]
theorem norm_vacuum (F : MassiveFreeScalarField m hm) : ‖F.vacuum‖ = 1 := by
  have h := F.vacuum_weyl 0
  rw [F.weyl_zero, one_apply_eq_self, wightmanTwoPoint_zero_left,
    inner_self_eq_norm_sq_to_K] at h
  simp only [Complex.zero_re, zero_div, neg_zero, Complex.ofReal_zero, Complex.exp_zero] at h
  have hsq : ‖F.vacuum‖ ^ 2 = 1 := by
    exact_mod_cast (by simpa using h : ((‖F.vacuum‖ ^ 2 : ℝ) : ℂ) = 1)
  nlinarith [norm_nonneg F.vacuum]

/-- Every Weyl operator $W(f)$ is unitary: $W(f)^* W(f) = I$ and $W(f) W(f)^* = I$. -/
@[category test, AMS 46 47 81]
theorem weyl_star_mul_self (F : MassiveFreeScalarField m hm) (f : SpacetimeTestFunction) :
    star (F.weyl f) * F.weyl f = 1 := by
  rw [F.weyl_star, F.weyl_mul, wightmanTwoPoint_neg_self_im]
  simp [F.weyl_zero]

/-- Every Weyl operator $W(f)$ satisfies $W(f) W(f)^* = I$. -/
@[category test, AMS 46 47 81]
theorem weyl_mul_star_self (F : MassiveFreeScalarField m hm) (f : SpacetimeTestFunction) :
    F.weyl f * star (F.weyl f) = 1 := by
  have h := F.weyl_star_mul_self (-f)
  rwa [F.weyl_star, neg_neg, ← F.weyl_star] at h

/-- Weyl operators whose test functions have vanishing causal commutator $\operatorname{Im}
W_m(f, g) = 0$ commute. -/
@[category API, AMS 46 81]
theorem weyl_commute_of_im_eq_zero (F : MassiveFreeScalarField m hm)
    {f g : SpacetimeTestFunction}
    (hfg : (wightmanTwoPoint m f g).im = 0) (hgf : (wightmanTwoPoint m g f).im = 0) :
    F.weyl f * F.weyl g = F.weyl g * F.weyl f := by
  rw [F.weyl_mul f g, F.weyl_mul g f, hfg, hgf, add_comm]

end MassiveFreeScalarField

/-! ### Open Quantum Problem 12 -/

/--
**Open Quantum Problem 12 (Bell inequalities for long range vacuum correlations).**
Let $m > 0$ and consider the massive free neutral scalar relativistic Bose field of mass $m$ in
$3 + 1$-dimensional Minkowski spacetime with Fock vacuum $\Omega$ and local von Neumann algebras
$\mathcal{A}(O)$. For every nonempty bounded open spacetime region $O$, does the vacuum still
violate the CHSH–Bell inequality ($\beta(\Omega; \mathcal{A}(O), \mathcal{A}(O + L e_1)) > 1$)
at arbitrarily large spacelike translation distances $L$?

Open Quantum Problem 12 (Krüger–Werner 2005, Problem 12) leaves the spacetime dimension ($3 + 1$)
and the quantification over localization regions unspecified. This theorem formalizes the
fixed-region translation reading in $3 + 1$ dimensions, while `variants.arbitrary_regions`
records the existential reading where the regions may grow with $L_0$. Summers and Werner (1985,
1987) proved maximal violation $\beta = \sqrt{2}$ for tangent wedges and exponential decay
$\beta \to 1$ as $L \to \infty$; whether $\beta$ stays strictly greater than $1$ for arbitrarily
large $L$ or reaches $1$ at some finite distance remains open.
-/
@[category research open, question, AMS 46 47 81]
theorem long_range_vacuum_bell_violation :
    ∀ (m : ℝ) (hm : 0 < m) (F : MassiveFreeScalarField m hm)
      (O : Set MinkowskiSpace), IsOpen O → O.Nonempty → Bornology.IsBounded O →
      ∀ L₀ : ℝ, ∃ L ≥ L₀,
        SpacelikeSeparated O (translateRegion (L • spatialUnit) O) ∧
        1 < bellCorrelation F.vacuum (F.localAlg O)
          (F.localAlg (translateRegion (L • spatialUnit) O)) := by
  sorry

/--
**Open Quantum Problem 12 (double-cone translation variant).**
For the massive free neutral scalar field of mass $m > 0$ and any nonempty double cone
$O = D(a, b)$ (with $b - a$ strictly future timelike), does the vacuum violate the CHSH–Bell
inequality between $O$ and $O + L e_1$ at arbitrarily large spacelike separations $L$?
-/
@[category research open, question, AMS 46 47 81]
theorem long_range_vacuum_bell_violation.variants.double_cones :
    ∀ (m : ℝ) (hm : 0 < m) (F : MassiveFreeScalarField m hm)
      (a b : MinkowskiSpace), FutureTimelike (b - a) →
      ∀ L₀ : ℝ, ∃ L ≥ L₀,
        SpacelikeSeparated (doubleCone a b)
          (translateRegion (L • spatialUnit) (doubleCone a b)) ∧
        1 < bellCorrelation F.vacuum (F.localAlg (doubleCone a b))
          (F.localAlg (translateRegion (L • spatialUnit) (doubleCone a b))) := by
  sorry

/--
**Open Quantum Problem 12 (arbitrary separated bounded regions variant).**
For the massive free neutral scalar field of mass $m > 0$ and every separation distance $L_0$, do
there exist nonempty bounded open spacelike separated regions $O_1, O_2$ at proper spacelike
distance at least $L_0$ such that the vacuum violates the CHSH–Bell inequality between
$\mathcal{A}(O_1)$ and $\mathcal{A}(O_2)$?
-/
@[category research open, question, AMS 46 47 81]
theorem long_range_vacuum_bell_violation.variants.arbitrary_regions :
    ∀ (m : ℝ) (hm : 0 < m) (F : MassiveFreeScalarField m hm) (L₀ : ℝ),
      ∃ (O₁ O₂ : Set MinkowskiSpace),
        IsOpen O₁ ∧ O₁.Nonempty ∧ Bornology.IsBounded O₁ ∧
        IsOpen O₂ ∧ O₂.Nonempty ∧ Bornology.IsBounded O₂ ∧
        SpacelikeSeparated O₁ O₂ ∧
        SpacelikeDistanceAtLeast L₀ O₁ O₂ ∧
        1 < bellCorrelation F.vacuum (F.localAlg O₁) (F.localAlg O₂) := by
  sorry

end OpenQuantumProblem12
