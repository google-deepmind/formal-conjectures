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
# Open Quantum Problem 33: Bell inequalities and operator algebras

**Problem (Tsirelson's problem).** Quantum Bell-type inequalities are defined for two (or more)
subsystems of a quantum system. The subsystems may be modeled either via local Hilbert spaces
(tensor factors of a global Hilbert space) or via commuting operator algebras acting on a single
Hilbert space. Are these two approaches equivalent? More generally, is the set of tensor-product
correlations dense in the set of commuting-operator correlations?

For finite alphabets of $m$ measurement settings and $k$ outcomes per party, a bipartite
correlation table (behavior) $p(a, b \mid x, y)$ belongs to:
- $C_q(m, k)$ (`C_q m k`): the finite-dimensional tensor-product quantum correlations, realized by
  POVMs $\{E_x^a\}_a$ on $\mathbb{C}^{d_A}$ and $\{F_y^b\}_b$ on $\mathbb{C}^{d_B}$ with a unit
  vector $\psi \in \mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ via
  $p(a, b \mid x, y) = \langle \psi, (E_x^a \otimes F_y^b)\psi \rangle$.
- $C_{qa}(m, k) := \overline{C_q(m, k)}$ (`C_qa m k`): the closure of $C_q(m, k)$ in the Euclidean
  topology on bipartite correlation tables (approximable quantum correlations). Correlations from
  infinite-dimensional tensor-product Hilbert spaces lie between $C_q$ and $C_{qa}$, so they share
  the same closure $C_{qa}$.
- $C_{qc}(m, k)$ (`C_qc m k`): the commuting-operator quantum correlations, realized by POVMs
  $\{E_x^a\}_a$ and $\{F_y^b\}_b$ on a single complex Hilbert space $\mathcal{H}$ with
  $[E_x^a, F_y^b] = 0$ and a unit vector $\psi \in \mathcal{H}$ via
  $p(a, b \mid x, y) = \langle \psi, E_x^a F_y^b \psi \rangle$.

These sets satisfy $C_q(m, k) \subseteq C_{qa}(m, k) \subseteq C_{qc}(m, k)$.

**Answer: no.**
- On finite-dimensional Hilbert spaces, the tensor-product and commuting-operator models coincide
  ($C_{qc}^{\mathrm{fin}}(m, k) = C_q(m, k)$) [Ts93, SW08], and in the CHSH scenario $(m, k) =
  (2, 2)$ one has $C_q(2, 2) = C_{qc}(2, 2)$.
- Junge–Navascués–Palazuelos–Pérez-García–Scholz–Werner [JNPP+11], Fritz [Fr12], and Ozawa [Oz13]
  proved that the density question ($\forall m, k,\; C_{qa}(m, k) = C_{qc}(m, k)$) is equivalent to
  Connes' embedding problem and Kirchberg's QWEP conjecture.
- Slofstra proved first that $C_q(m, k) \ne C_{qc}(m, k)$ for some $m, k$ [Sl20], and then that
  $C_q(m, k)$ is not closed in general, i.e. $C_q(m, k) \subsetneq C_{qa}(m, k)$ [Sl19].
- Ji, Natarajan, Vidick, Wright, and Yuen [JNVWY20] proved $\mathrm{MIP}^* = \mathrm{RE}$, which
  combined with the Navascués–Pironio–Acín hierarchy [NPA07] refutes the density question: there
  exist $m, k$ such that $C_{qa}(m, k) \subsetneq C_{qc}(m, k)$, settling Open Quantum Problem 33
  and refuting Connes' embedding problem in the negative.

*References:*
- Open Quantum Problems, Problem 33:
  <https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-and-operator-algebras>
- Formal Conjectures issue #3450:
  <https://github.com/google-deepmind/formal-conjectures/issues/3450>
- [Ts93] B. S. Tsirelson, *Some results and problems on quantum Bell-type inequalities*,
  Hadronic J. Suppl. 8, 329–345 (1993).
- [NPA07] M. Navascués, S. Pironio and A. Acín, *Bounding the set of quantum correlations*,
  Phys. Rev. Lett. 98, 010401 (2007),
  [arXiv:quant-ph/0607119](https://arxiv.org/abs/quant-ph/0607119).
- [SW08] V. B. Scholz and R. F. Werner, *Tsirelson's Problem*,
  [arXiv:0812.4305](https://arxiv.org/abs/0812.4305) (2008).
- [JNPP+11] M. Junge, M. Navascués, C. Palazuelos, D. Pérez-García, V. B. Scholz and R. F. Werner,
  *Connes' embedding problem and Tsirelson's problem*, J. Math. Phys. 52, 012102 (2011),
  [arXiv:1008.1142](https://arxiv.org/abs/1008.1142).
- [Fr12] T. Fritz, *Tsirelson's problem and Kirchberg's conjecture*,
  Rev. Math. Phys. 24(5), 1250012 (2012),
  [arXiv:1008.1168](https://arxiv.org/abs/1008.1168).
- [Oz13] N. Ozawa, *About the Connes embedding conjecture: algebraic approaches*,
  Jpn. J. Math. 8(1), 147–183 (2013),
  [arXiv:1212.1700](https://arxiv.org/abs/1212.1700).
- [Sl19] W. Slofstra, *The set of quantum correlations is not closed*,
  Forum Math. Pi 7, e1 (2019),
  [arXiv:1703.08618](https://arxiv.org/abs/1703.08618).
- [Sl20] W. Slofstra,
  *Tsirelson's problem and an embedding theorem for groups arising from non-local games*,
  J. Amer. Math. Soc. 33, 1–56 (2020),
  [arXiv:1606.03140](https://arxiv.org/abs/1606.03140).
- [JNVWY20] Z. Ji, A. Natarajan, T. Vidick, J. Wright and H. Yuen, *MIP\* = RE*,
  [arXiv:2001.04383](https://arxiv.org/abs/2001.04383) (2020);
  Commun. ACM 64(11), 131–138 (2021).
-/

@[expose] public section

open scoped Matrix Kronecker InnerProductSpace ComplexOrder

noncomputable section

namespace OpenQuantumProblem33

/-! ### Bipartite correlation tables and POVMs -/

/-- A bipartite correlation table (behavior) with `m` measurement settings and `k` outcomes per
party, assigning a real value $p(a, b \mid x, y)$ to each pair of settings `(x, y)` and pair of
outcomes `(a, b)`. -/
abbrev Correlation (m k : ℕ) : Type :=
  Fin m × Fin m → Fin k × Fin k → ℝ

/-- A correlation table is a valid family of conditional probability distributions if all entries
are nonnegative and the outcome probabilities sum to `1` for every setting pair `(x, y)`. -/
def IsCorrelation {m k : ℕ} (p : Correlation m k) : Prop :=
  (∀ x y a b, 0 ≤ p (x, y) (a, b)) ∧ ∀ x y, ∑ a : Fin k, ∑ b : Fin k, p (x, y) (a, b) = 1

/-- The deterministic bipartite correlation table induced by local response functions
`f, g : Fin m → Fin k`. -/
def deterministicCorrelation {m k : ℕ} (f g : Fin m → Fin k) : Correlation m k :=
  fun xy ab => if ab.1 = f xy.1 ∧ ab.2 = g xy.2 then 1 else 0

/-- A finite-dimensional POVM with `k` outcomes on $\mathbb{C}^d$ is a family of positive
semidefinite matrices summing to the identity matrix. -/
def IsMatrixPOVM {d k : ℕ} (E : Fin k → Matrix (Fin d) (Fin d) ℂ) : Prop :=
  (∀ a, (E a).PosSemidef) ∧ ∑ a, E a = 1

/-- A POVM with `k` outcomes on a complex Hilbert space `H` is a family of positive bounded
linear operators summing to the identity operator. -/
def IsPOVM {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {k : ℕ} (E : Fin k → H →L[ℂ] H) : Prop :=
  (∀ a, (E a).IsPositive) ∧ ∑ a, E a = 1

/-! ### Quantum correlation sets $C_q$, $C_{qa}$, $C_{qc}$ -/

/-- The set $C_q(m, k)$ of finite-dimensional tensor-product quantum correlations: there exist
local dimensions $d_A, d_B$, matrix POVMs $\{E_x^a\}_a$ on $\mathbb{C}^{d_A}$ and $\{F_y^b\}_b$ on
$\mathbb{C}^{d_B}$, and a unit vector $\psi \in \mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ such
that $p(a, b \mid x, y) = \operatorname{Re}\langle \psi, (E_x^a \otimes F_y^b)\psi \rangle$. -/
def C_q (m k : ℕ) : Set (Correlation m k) :=
  {p | ∃ (dA dB : ℕ)
      (E : Fin m → Fin k → Matrix (Fin dA) (Fin dA) ℂ)
      (F : Fin m → Fin k → Matrix (Fin dB) (Fin dB) ℂ)
      (ψ : EuclideanSpace ℂ (Fin dA × Fin dB)),
    (∀ x, IsMatrixPOVM (E x)) ∧ (∀ y, IsMatrixPOVM (F y)) ∧ ‖ψ‖ = 1 ∧
    ∀ x y a b, p (x, y) (a, b) = (⟪ψ, Matrix.toEuclideanLin (E x a ⊗ₖ F y b) ψ⟫_ℂ).re}

/-- The set $C_{qa}(m, k) := \overline{C_q(m, k)}$ of approximable quantum correlations, defined as
the topological closure of $C_q(m, k)$ in the space of bipartite correlation tables. -/
def C_qa (m k : ℕ) : Set (Correlation m k) :=
  closure (C_q m k)

/-- The set $C_{qc}(m, k)$ of commuting-operator quantum correlations: there exist a complex
Hilbert space `H`, POVMs $\{E_x^a\}_a$ and $\{F_y^b\}_b$ in $B(H)$ with $[E_x^a, F_y^b] = 0$,
and a unit vector $\psi \in H$ such that
$p(a, b \mid x, y) = \operatorname{Re}\langle \psi, E_x^a F_y^b \psi \rangle$.

Quantifying over `H : Type` is without loss of generality for finite `m, k`, since the closed
linear span of all words in $\{E_x^a, F_y^b\}$ applied to $\psi$ is a separable Hilbert space. -/
def C_qc (m k : ℕ) : Set (Correlation m k) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (E F : Fin m → Fin k → H →L[ℂ] H) (ψ : H),
    (∀ x, IsPOVM (E x)) ∧ (∀ y, IsPOVM (F y)) ∧
    (∀ x y a b, E x a * F y b = F y b * E x a) ∧
    ‖ψ‖ = 1 ∧
    ∀ x y a b, p (x, y) (a, b) = (⟪ψ, E x a (F y b ψ)⟫_ℂ).re}

/-- The set $C_{qc}^{\mathrm{fin}}(m, k)$ of commuting-operator quantum correlations realized on
a finite-dimensional complex Hilbert space. -/
def C_qc_fin (m k : ℕ) : Set (Correlation m k) :=
  {p | ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
      (_ : FiniteDimensional ℂ H)
      (E F : Fin m → Fin k → H →L[ℂ] H) (ψ : H),
    (∀ x, IsPOVM (E x)) ∧ (∀ y, IsPOVM (F y)) ∧
    (∀ x y a b, E x a * F y b = F y b * E x a) ∧
    ‖ψ‖ = 1 ∧
    ∀ x y a b, p (x, y) (a, b) = (⟪ψ, E x a (F y b ψ)⟫_ℂ).re}

/-! ### Basic API and unit tests -/

/-- A positive semidefinite complex matrix induces a positive continuous linear operator on
`EuclideanSpace`. -/
@[category API, AMS 15 47 81]
theorem matrix_posSemidef_toContinuousLinearMap {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℂ} (hM : M.PosSemidef) :
    M.toEuclideanLin.toContinuousLinearMap.IsPositive := by
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian, fun v => ?_⟩
  change 0 ≤ (⟪M.toEuclideanLin v, v⟫_ℂ).re
  rw [Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian]
  rw [EuclideanSpace.inner_eq_star_dotProduct, Matrix.toLpLin_apply, dotProduct_comm]
  exact hM.re_dotProduct_nonneg v.ofLp

/-- Every correlation in $C_q(m, k)$ lies in $C_{qa}(m, k)$. -/
@[category API, AMS 46 81]
theorem C_q_subset_C_qa (m k : ℕ) : C_q m k ⊆ C_qa m k :=
  subset_closure

/-- Every finite-dimensional commuting-operator correlation lies in $C_{qc}(m, k)$. -/
@[category API, AMS 46 47 81]
theorem C_qc_fin_subset_C_qc (m k : ℕ) : C_qc_fin m k ⊆ C_qc m k := by
  rintro p ⟨H, _, _, _, _, E, F, ψ, hE, hF, hcomm, hψ, hp⟩
  exact ⟨H, inferInstance, inferInstance, inferInstance, E, F, ψ, hE, hF, hcomm, hψ, hp⟩

/-- Every finite-dimensional tensor-product correlation lies in $C_{qc}^{\mathrm{fin}}(m, k)$. -/
@[category API, AMS 46 47 81]
theorem C_q_subset_C_qc_fin (m k : ℕ) : C_q m k ⊆ C_qc_fin m k := by
  rintro p ⟨dA, dB, E, F, ψ, hE, hF, hψ, hp⟩
  let H := EuclideanSpace ℂ (Fin dA × Fin dB)
  let E' : Fin m → Fin k → H →L[ℂ] H := fun x a =>
    (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)).toEuclideanLin.toContinuousLinearMap
  let F' : Fin m → Fin k → H →L[ℂ] H := fun y b =>
    ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ F y b).toEuclideanLin.toContinuousLinearMap
  refine ⟨H, inferInstance, inferInstance, inferInstance, inferInstance, E', F', ψ, ?_, ?_, ?_,
    hψ, ?_⟩
  · intro x
    refine ⟨fun a => matrix_posSemidef_toContinuousLinearMap ((hE x).1 a |>.kronecker .one), ?_⟩
    have hsum : ∑ a : Fin k, (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) = 1 := by
      have : ∑ a : Fin k, (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) =
          (∑ a : Fin k, E x a) ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ) := by
        ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
        simp [Matrix.sum_apply, Finset.sum_mul]
      rw [this, (hE x).2, Matrix.one_kronecker_one]
    ext v i
    have h1 := congrArg (fun M => (M *ᵥ v.ofLp) i) hsum
    rw [Matrix.sum_mulVec, Finset.sum_apply, Matrix.one_mulVec] at h1
    rw [sum_apply, one_apply_eq_self, WithLp.ofLp_sum, Finset.sum_apply]
    exact h1
  · intro y
    refine ⟨fun b => matrix_posSemidef_toContinuousLinearMap (Matrix.PosSemidef.one.kronecker
      ((hF y).1 b)), ?_⟩
    have hsum : ∑ b : Fin k, ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ F y b) = 1 := by
      have : ∑ b : Fin k, ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ F y b) =
          (1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ (∑ b : Fin k, F y b) := by
        ext ⟨r₁, r₂⟩ ⟨c₁, c₂⟩
        simp [Matrix.sum_apply, Finset.mul_sum]
      rw [this, (hF y).2, Matrix.one_kronecker_one]
    ext v i
    have h1 := congrArg (fun M => (M *ᵥ v.ofLp) i) hsum
    rw [Matrix.sum_mulVec, Finset.sum_apply, Matrix.one_mulVec] at h1
    rw [sum_apply, one_apply_eq_self, WithLp.ofLp_sum, Finset.sum_apply]
    exact h1
  · intro x y a b
    have hmul : (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) *
        ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ F y b) =
        ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ F y b) *
        (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) := by
      rw [← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      simp
    ext v i
    have h1 := congrArg (fun M => (M *ᵥ v.ofLp) i) hmul
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec] at h1
    exact h1
  · intro x y a b
    rw [hp x y a b]
    have hmul : (E x a ⊗ₖ (1 : Matrix (Fin dB) (Fin dB) ℂ)) *
        ((1 : Matrix (Fin dA) (Fin dA) ℂ) ⊗ₖ F y b) = E x a ⊗ₖ F y b := by
      rw [← Matrix.mul_kronecker_mul]
      simp
    have hcomp : E' x a (F' y b ψ) = Matrix.toEuclideanLin (E x a ⊗ₖ F y b) ψ := by
      ext i
      have h1 := congrArg (fun M => (M *ᵥ ψ.ofLp) i) hmul
      rw [← Matrix.mulVec_mulVec] at h1
      exact h1
    rw [hcomp]

/-- Every finite-dimensional tensor-product correlation lies in $C_{qc}(m, k)$. -/
@[category API, AMS 46 47 81]
theorem C_q_subset_C_qc (m k : ℕ) : C_q m k ⊆ C_qc m k :=
  (C_q_subset_C_qc_fin m k).trans (C_qc_fin_subset_C_qc m k)

/-- Every commuting-operator correlation table is a valid family of conditional probability
distributions. -/
@[category API, AMS 46 47 81]
theorem isCorrelation_of_mem_C_qc {m k : ℕ} {p : Correlation m k} (hp : p ∈ C_qc m k) :
    IsCorrelation p := by
  obtain ⟨H, _, _, _, E, F, ψ, hE, hF, hcomm, hψ, hpeq⟩ := hp
  constructor
  · intro x y a b
    rw [hpeq x y a b]
    have hEa : 0 ≤ E x a := ContinuousLinearMap.nonneg_iff_isPositive.mpr ((hE x).1 a)
    have hFb : 0 ≤ F y b := ContinuousLinearMap.nonneg_iff_isPositive.mpr ((hF y).1 b)
    have hprod : (E x a * F y b).IsPositive :=
      ContinuousLinearMap.nonneg_iff_isPositive.mp (Commute.mul_nonneg hEa hFb (hcomm x y a b))
    exact hprod.re_inner_nonneg_right ψ
  · intro x y
    calc
      ∑ a : Fin k, ∑ b : Fin k, p (x, y) (a, b)
          = ∑ a : Fin k, ∑ b : Fin k, (⟪ψ, E x a (F y b ψ)⟫_ℂ).re := by
            simp_rw [hpeq]
      _ = (⟪ψ, (∑ a : Fin k, E x a) ((∑ b : Fin k, F y b) ψ)⟫_ℂ).re := by
            simp_rw [← Complex.re_sum, ← inner_sum, ← map_sum, ← sum_apply]
      _ = (⟪ψ, ψ⟫_ℂ).re := by
            rw [(hE x).2, (hF y).2]
            simp
      _ = 1 := by
            rw [← RCLike.re_eq_complex_re, inner_self_eq_norm_sq, hψ, one_pow]

/-- Every correlation in $C_{qc}(m, k)$ satisfies the no-signaling conditions. -/
@[category API, AMS 46 47 81]
theorem noSignaling_of_mem_C_qc {m k : ℕ} {p : Correlation m k} (hp : p ∈ C_qc m k) :
    (∀ x y₁ y₂ a, ∑ b : Fin k, p (x, y₁) (a, b) = ∑ b : Fin k, p (x, y₂) (a, b)) ∧
    (∀ x₁ x₂ y b, ∑ a : Fin k, p (x₁, y) (a, b) = ∑ a : Fin k, p (x₂, y) (a, b)) := by
  obtain ⟨H, _, _, _, E, F, ψ, hE, hF, -, -, hpeq⟩ := hp
  constructor
  · intro x y₁ y₂ a
    have hmargin (y : Fin m) : ∑ b : Fin k, p (x, y) (a, b) = (⟪ψ, E x a ψ⟫_ℂ).re := by
      simp_rw [hpeq, ← Complex.re_sum, ← inner_sum, ← map_sum, ← sum_apply,
        (hF y).2, one_apply_eq_self]
    rw [hmargin y₁, hmargin y₂]
  · intro x₁ x₂ y b
    have hmargin (x : Fin m) : ∑ a : Fin k, p (x, y) (a, b) = (⟪ψ, F y b ψ⟫_ℂ).re := by
      simp_rw [hpeq, ← Complex.re_sum, ← inner_sum, ← sum_apply,
        (hE x).2, one_apply_eq_self]
    rw [hmargin x₁, hmargin x₂]

/-- Every local deterministic correlation lies in $C_q(m, k)$. -/
@[category test, AMS 46 81]
theorem deterministicCorrelation_mem_C_q {m k : ℕ} (f g : Fin m → Fin k) :
    deterministicCorrelation f g ∈ C_q m k := by
  let E : Fin m → Fin k → Matrix (Fin 1) (Fin 1) ℂ := fun x a => if a = f x then 1 else 0
  let F : Fin m → Fin k → Matrix (Fin 1) (Fin 1) ℂ := fun y b => if b = g y then 1 else 0
  let ψ : EuclideanSpace ℂ (Fin 1 × Fin 1) := EuclideanSpace.single (0, 0) (1 : ℂ)
  refine ⟨1, 1, E, F, ψ, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun a => ?_, by simp [E]⟩
    by_cases ha : a = f x <;> simp [E, ha, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
  · intro y
    refine ⟨fun b => ?_, by simp [F]⟩
    by_cases hb : b = g y <;> simp [F, hb, Matrix.PosSemidef.one, Matrix.PosSemidef.zero]
  · simp [ψ]
  · intro x y a b
    by_cases ha : a = f x <;> by_cases hb : b = g y <;>
      simp [deterministicCorrelation, E, F, ψ, ha, hb]

/-- Every local deterministic correlation is a valid correlation table. -/
@[category test, AMS 46 81]
theorem isCorrelation_deterministicCorrelation {m k : ℕ} (f g : Fin m → Fin k) :
    IsCorrelation (deterministicCorrelation f g) :=
  isCorrelation_of_mem_C_qc (C_q_subset_C_qc m k (deterministicCorrelation_mem_C_q f g))

/-- Every POVM element on a complex Hilbert space is a contraction ($\|E_a\| \le 1$). -/
@[category API, AMS 46 47 81]
theorem IsPOVM.norm_le_one {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {k : ℕ} {E : Fin k → H →L[ℂ] H} (hE : IsPOVM E) (a : Fin k) :
    ‖E a‖ ≤ 1 := by
  have hnonneg : ∀ b, 0 ≤ E b := fun b => ContinuousLinearMap.nonneg_iff_isPositive.mpr (hE.1 b)
  have hle : E a ≤ 1 := by
    rw [← hE.2]
    exact Finset.single_le_sum (fun b _ => hnonneg b) (Finset.mem_univ a)
  exact (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle (hnonneg a)).trans
    ContinuousLinearMap.norm_id_le

/-- Block-diagonal operator on the $\ell^2$-direct sum `lp H 2` induced by a uniformly contractive
family of operators `T n : H n →L[ℂ] H n`. -/
private def blockDiag {H : ℕ → Type} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)]
    (T : ∀ n, H n →L[ℂ] H n) (hT : ∀ n, ‖T n‖ ≤ 1) :
    lp H 2 →L[ℂ] lp H 2 :=
  LinearMap.mkContinuous
    { toFun := fun v => ⟨fun n => T n (v n), (v.2).mono' fun n =>
        ((T n).le_opNorm (v n)).trans <| by
          simpa using mul_le_mul_of_nonneg_right (hT n) (norm_nonneg (v n))⟩
      map_add' := fun v w => by ext n; exact map_add (T n) (v n) (w n)
      map_smul' := fun c v => by ext n; exact map_smul (T n) c (v n) }
    1
    (fun v => by
      rw [one_mul]
      exact lp.norm_mono (by simp) fun n =>
        ((T n).le_opNorm (v n)).trans <| by
          simpa using mul_le_mul_of_nonneg_right (hT n) (norm_nonneg (v n)))

@[category API, AMS 46 47 81]
private lemma blockDiag_isPositive {H : ℕ → Type} [∀ n, NormedAddCommGroup (H n)]
    [∀ n, InnerProductSpace ℂ (H n)] {T : ∀ n, H n →L[ℂ] H n}
    (hT : ∀ n, ‖T n‖ ≤ 1) (hpos : ∀ n, (T n).IsPositive) :
    (blockDiag T hT).IsPositive := by
  refine ⟨fun v w => ?_, fun v => ?_⟩
  · change ∑' n, ⟪T n (v n), w n⟫_ℂ = ∑' n, ⟪v n, T n (w n)⟫_ℂ
    congr 1; ext n
    exact (hpos n).inner_left_eq_inner_right (v n) (w n)
  · change 0 ≤ (∑' n, ⟪T n (v n), v n⟫_ℂ).re
    have hsum : Summable fun n => ⟪T n (v n), v n⟫_ℂ := lp.summable_inner (blockDiag T hT v) v
    rw [← Complex.reCLM_apply, Complex.reCLM.map_tsum hsum]
    exact tsum_nonneg fun n => (hpos n).re_inner_nonneg_left (v n)

/-- GNS realization of a commuting-operator correlation from a state on a unital C*-algebra. -/
@[category API, AMS 46 47 81]
theorem mem_C_qc_of_state {A : Type} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
    {m k : ℕ} {p : Correlation m k} (ω : A →ₚ[ℂ] ℂ) (hω1 : ω 1 = 1)
    (E F : Fin m → Fin k → A)
    (hE_pos : ∀ x a, 0 ≤ E x a) (hE_sum : ∀ x, ∑ a, E x a = 1)
    (hF_pos : ∀ y b, 0 ≤ F y b) (hF_sum : ∀ y, ∑ b, F y b = 1)
    (hcomm : ∀ x y a b, E x a * F y b = F y b * E x a)
    (hp : ∀ x y a b, p (x, y) (a, b) = (ω (E x a * F y b)).re) :
    p ∈ C_qc m k := by
  let π := ω.gnsStarAlgHom
  let ζ : ω.GNS := (ω.toPreGNS 1 : ω.PreGNS)
  have hπ_eval (a : A) : ⟪ζ, π a ζ⟫_ℂ = ω a := by
    change ⟪(ω.toPreGNS 1 : ω.GNS), ω.gnsNonUnitalStarAlgHom a (ω.toPreGNS 1 : ω.GNS)⟫_ℂ = ω a
    rw [PositiveLinearMap.gnsNonUnitalStarAlgHom_apply_coe,
      UniformSpace.Completion.inner_coe, PositiveLinearMap.preGNS_inner_def]
    simp
  refine ⟨ω.GNS, inferInstance, inferInstance, inferInstance,
    fun x a => π (E x a), fun y b => π (F y b), ζ, ?_, ?_, ?_, ?_, ?_⟩
  · intro x
    refine ⟨fun a => ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg π (hE_pos x a)), ?_⟩
    rw [← map_sum, hE_sum x, map_one]
  · intro y
    refine ⟨fun b => ContinuousLinearMap.nonneg_iff_isPositive.mp (map_nonneg π (hF_pos y b)), ?_⟩
    rw [← map_sum, hF_sum y, map_one]
  · intro x y a b
    rw [← map_mul, ← map_mul, hcomm x y a b]
  · have hsq : ‖ζ‖ ^ 2 = 1 := by
      have h1 : ⟪ζ, ζ⟫_ℂ = 1 := by simpa [hω1] using hπ_eval 1
      rw [inner_self_eq_norm_sq_to_K] at h1
      exact Complex.ofReal_injective (by simpa using h1)
    nlinarith [norm_nonneg ζ]
  · intro x y a b
    rw [hp x y a b]
    change (ω (E x a * F y b)).re = (⟪ζ, (π (E x a) * π (F y b)) ζ⟫_ℂ).re
    rw [← map_mul, hπ_eval]

/-- The set $C_{qc}(m, k)$ is closed in the space of bipartite correlation tables. -/
@[category API, AMS 46 47 81]
theorem isClosed_C_qc (m k : ℕ) : IsClosed (C_qc m k) := by
  rw [← closure_subset_iff_isClosed]
  intro p hp
  obtain ⟨u, hu_mem, hu_tend⟩ := mem_closure_iff_seq_limit.mp hp
  choose H hN hI hC E F ψ hE hF hcomm hψ hu_eq using hu_mem
  let _ := hN
  let _ := hI
  let _ := hC
  let E_op : Fin m → Fin k → lp H 2 →L[ℂ] lp H 2 := fun x a =>
    blockDiag (fun n => E n x a) (fun n => (hE n x).norm_le_one a)
  let F_op : Fin m → Fin k → lp H 2 →L[ℂ] lp H 2 := fun y b =>
    blockDiag (fun n => F n y b) (fun n => (hF n y).norm_le_one b)
  let U : Ultrafilter ℕ := Ultrafilter.of Filter.atTop
  have hU : (U : Filter ℕ) ≤ Filter.atTop := Ultrafilter.of_le Filter.atTop
  let eval (A : lp H 2 →L[ℂ] lp H 2) (n : ℕ) : ℂ :=
    ⟪lp.single 2 n (ψ n), A (lp.single 2 n (ψ n))⟫_ℂ
  have hnorm_single (n : ℕ) : ‖lp.single 2 n (ψ n)‖ = 1 := by
    rw [lp.norm_single (by norm_num : (0 : ENNReal) < 2), hψ n]
  have hTend (A : lp H 2 →L[ℂ] lp H 2) :
      Filter.Tendsto (eval A) (U : Filter ℕ) (nhds (Filter.limUnder (U : Filter ℕ) (eval A))) := by
    have hmem : ∀ n, eval A n ∈ Metric.closedBall (0 : ℂ) ‖A‖ := fun n => by
      rw [Metric.mem_closedBall, dist_zero_right]
      calc ‖eval A n‖ ≤ ‖lp.single 2 n (ψ n)‖ * ‖A (lp.single 2 n (ψ n))‖ :=
            norm_inner_le_norm _ _
        _ ≤ 1 * (‖A‖ * 1) := by
            rw [hnorm_single n]
            gcongr
            simpa [hnorm_single n] using A.le_opNorm (lp.single 2 n (ψ n))
        _ = ‖A‖ := by ring
    have hle : (U.map (eval A) : Filter ℂ) ≤ Filter.principal (Metric.closedBall (0 : ℂ) ‖A‖) :=
      Filter.le_principal_iff.mpr <| by
        rw [Ultrafilter.coe_map, Filter.mem_map]
        exact Filter.Eventually.of_forall hmem
    obtain ⟨c, -, hc⟩ := (isCompact_closedBall (0 : ℂ) ‖A‖).ultrafilter_le_nhds (U.map (eval A)) hle
    exact tendsto_nhds_limUnder ⟨c, hc⟩
  let ω : (lp H 2 →L[ℂ] lp H 2) →ₚ[ℂ] ℂ :=
    PositiveLinearMap.mk₀
      { toFun := fun A => Filter.limUnder (U : Filter ℕ) (eval A)
        map_add' := fun A B =>
          tendsto_nhds_unique (hTend (A + B))
            (by simpa [eval, inner_add_right] using (hTend A).add (hTend B))
        map_smul' := fun c A =>
          tendsto_nhds_unique (hTend (c • A))
            (by simpa [eval, inner_smul_right] using (hTend A).const_mul c) }
      (fun A hA => by
        have hpos : A.IsPositive := ContinuousLinearMap.nonneg_iff_isPositive.mp hA
        have hre : (0 : ℝ) ≤ (Filter.limUnder (U : Filter ℕ) (eval A)).re :=
          ge_of_tendsto (Complex.continuous_re.continuousAt.tendsto.comp (hTend A))
            (Filter.Eventually.of_forall fun n => hpos.re_inner_nonneg_right _)
        have him : (Filter.limUnder (U : Filter ℕ) (eval A)).im = 0 :=
          tendsto_nhds_unique (Complex.continuous_im.continuousAt.tendsto.comp (hTend A))
            (by
              have h0 : ∀ n, (eval A n).im = 0 := fun n =>
                (Complex.nonneg_iff.mp (hpos.inner_nonneg_right _)).2.symm
              change Filter.Tendsto (fun n => (eval A n).im) (U : Filter ℕ) (nhds 0)
              simp_rw [h0]
              exact tendsto_const_nhds)
        exact Complex.nonneg_iff.mpr ⟨hre, him.symm⟩)
  refine mem_C_qc_of_state ω ?_ E_op F_op ?_ ?_ ?_ ?_ ?_ ?_
  · refine tendsto_nhds_unique (hTend 1) ?_
    have h1 : eval 1 = fun _ => (1 : ℂ) := funext fun n => by
      change ⟪lp.single 2 n (ψ n), lp.single 2 n (ψ n)⟫_ℂ = 1
      rw [inner_self_eq_norm_sq_to_K, hnorm_single n]
      norm_num
    rw [h1]
    exact tendsto_const_nhds
  · exact fun x a => ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (blockDiag_isPositive _ fun n => (hE n x).1 a)
  · intro x
    ext v n
    have h1 := congrArg (fun T : H n →L[ℂ] H n => T (v n)) (hE n x).2
    rw [sum_apply, one_apply_eq_self] at h1
    rw [sum_apply, one_apply_eq_self, lp.coeFn_sum, Finset.sum_apply]
    exact h1
  · exact fun y b => ContinuousLinearMap.nonneg_iff_isPositive.mpr
      (blockDiag_isPositive _ fun n => (hF n y).1 b)
  · intro y
    ext v n
    have h1 := congrArg (fun T : H n →L[ℂ] H n => T (v n)) (hF n y).2
    rw [sum_apply, one_apply_eq_self] at h1
    rw [sum_apply, one_apply_eq_self, lp.coeFn_sum, Finset.sum_apply]
    exact h1
  · intro x y a b
    ext v n
    have h1 := congrArg (fun T : H n →L[ℂ] H n => T (v n)) (hcomm n x y a b)
    simpa [E_op, F_op, blockDiag] using h1
  · intro x y a b
    have hp_tend : Filter.Tendsto (fun n => u n (x, y) (a, b)) (U : Filter ℕ)
        (nhds (p (x, y) (a, b))) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp hu_tend (x, y)) (a, b)).mono_left hU
    have heval_eq : ∀ n, (eval (E_op x a * F_op y b) n).re = u n (x, y) (a, b) := fun n => by
      rw [hu_eq n x y a b]
      congr 1
      change ⟪lp.single 2 n (ψ n), E_op x a (F_op y b (lp.single 2 n (ψ n)))⟫_ℂ =
        ⟪ψ n, E n x a (F n y b (ψ n))⟫_ℂ
      rw [lp.inner_single_left]
      simp [E_op, F_op, blockDiag]
    have hre_tend : Filter.Tendsto (fun n => u n (x, y) (a, b)) (U : Filter ℕ)
        (nhds (ω (E_op x a * F_op y b)).re) := by
      convert Complex.continuous_re.continuousAt.tendsto.comp
        (hTend (E_op x a * F_op y b)) using 1
      · ext n
        exact (heval_eq n).symm
      · rfl
    exact tendsto_nhds_unique hp_tend hre_tend

/-- Every approximable quantum correlation lies in $C_{qc}(m, k)$, i.e.
$C_{qa}(m, k) \subseteq C_{qc}(m, k)$. -/
@[category API, AMS 46 47 81]
theorem C_qa_subset_C_qc (m k : ℕ) : C_qa m k ⊆ C_qc m k :=
  closure_minimal (C_q_subset_C_qc m k) (isClosed_C_qc m k)

/-! ### Main theorems: Tsirelson's problem and variants -/

/--
**Open Quantum Problem 33 (Tsirelson's problem, density / approximation form).**
Is the set $C_q(m, k)$ of finite-dimensional tensor-product quantum correlations dense in the
set $C_{qc}(m, k)$ of commuting-operator quantum correlations for every finite bipartite Bell
scenario $(m, k)$, i.e., does $C_{qa}(m, k) = C_{qc}(m, k)$ hold for all $m, k$?

**Answer: no.** Ji, Natarajan, Vidick, Wright, and Yuen [JNVWY20] proved
$\mathrm{MIP}^* = \mathrm{RE}$, which implies that there exist $m, k$ with
$C_{qa}(m, k) \subsetneq C_{qc}(m, k)$. By [JNPP+11, Fr12, Oz13], this simultaneously refutes
Connes' embedding problem and Kirchberg's QWEP conjecture.
-/
@[category research solved, question, AMS 46 47 81]
theorem tsirelson_problem : ¬ ∀ m k : ℕ, C_qa m k = C_qc m k := by
  sorry

/--
**Open Quantum Problem 33 (exact equivalence form).**
Are the finite-dimensional tensor-product and commuting-operator quantum correlation sets equal
in every finite bipartite Bell scenario, i.e., does $C_q(m, k) = C_{qc}(m, k)$ hold for all
$m, k$?

**Answer: no.** First refuted by Slofstra [Sl20], and also an immediate consequence of
`tsirelson_problem` since $C_q(m, k) \subseteq C_{qa}(m, k) \subseteq C_{qc}(m, k)$.
-/
@[category research solved, question, AMS 46 47 81]
theorem tsirelson_problem.variants.exact : ¬ ∀ m k : ℕ, C_q m k = C_qc m k := by
  intro h
  refine tsirelson_problem fun m k => Set.Subset.antisymm (C_qa_subset_C_qc m k) ?_
  rw [← h m k]
  exact C_q_subset_C_qa m k

/--
Slofstra [Sl19]: the set $C_q(m, k)$ of finite-dimensional tensor-product quantum correlations is
not closed in general, i.e. $C_q(m, k) \subsetneq C_{qa}(m, k)$ for some $m, k$.
-/
@[category research solved, AMS 46 47 81]
theorem tsirelson_problem.variants.not_closed : ¬ ∀ m k : ℕ, C_q m k = C_qa m k := by
  sorry

/--
Tsirelson [Ts93] and Scholz–Werner [SW08]: on finite-dimensional Hilbert spaces, the
commuting-operator and tensor-product approaches coincide, i.e.,
$C_{qc}^{\mathrm{fin}}(m, k) = C_q(m, k)$ for all $m, k$.
-/
@[category research solved, AMS 46 47 81]
theorem tsirelson_problem.variants.finite_dim (m k : ℕ) : C_qc_fin m k = C_q m k := by
  sorry

/--
In the $(2, 2)$ (CHSH) Bell scenario with two binary measurements per party, the tensor-product
and commuting-operator quantum correlation sets coincide: $C_q(2, 2) = C_{qc}(2, 2)$ (and hence
both equal $C_{qa}(2, 2)$).
-/
@[category research solved, AMS 46 47 81]
theorem tsirelson_problem.variants.chsh : C_q 2 2 = C_qc 2 2 := by
  sorry

end OpenQuantumProblem33

end
