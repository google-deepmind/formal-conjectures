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
# Open Quantum Problem 48: The entanglement cost of $f$-routing

$f$-routing is a one-round non-local quantum computation task arising from quantum
position-verification [KMS11, BFSS13]. Given a Boolean function
$f : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$, Alice receives a quantum system $Q$ (a qubit)
together with a classical input $x \in \{0,1\}^n$, while Bob receives $y \in \{0,1\}^n$. Before
the inputs arrive, Alice and Bob share a bipartite resource state $\rho$ on
$\mathbb{C}^d \otimes \mathbb{C}^d$; the entanglement cost of the protocol is $\log_2 d$.

Upon receiving $x$ and $y$, Alice applies a local quantum channel $\mathcal{V}_x^A$ to $Q$ and her
half of $\rho$, producing a register she keeps and a message she sends to Bob; simultaneously, Bob
applies a local quantum channel $\mathcal{V}_y^B$ to his half of $\rho$, producing a message he
sends to Alice and a register he keeps. After this single simultaneous communication round, Alice
applies a decoding channel $\mathcal{W}_x^A$ to her retained register and Bob's message, and Bob
applies a decoding channel $\mathcal{W}_y^B$ to Alice's message and his retained register. Let
$\Omega_{xy}^A$ and $\Omega_{xy}^B$ be the resulting induced quantum channels from $Q$ to Alice's
and Bob's final output systems.

For $\varepsilon \ge 0$, the protocol is *$\varepsilon$-sound* if
$$\|\Omega_{xy}^A - \mathcal{I}\|_\diamond \le \varepsilon \quad \text{whenever } f(x, y) = 0,
\qquad
\|\Omega_{xy}^B - \mathcal{I}\|_\diamond \le \varepsilon \quad \text{whenever } f(x, y) = 1,$$
where $\mathcal{I}$ is the identity channel on $Q$ and $\|\cdot\|_\diamond$ is the diamond norm.
The $\varepsilon$-sound entanglement cost $E_\varepsilon(f)$ is the minimum of $\log_2 d$ over all
$\varepsilon$-sound $f$-routing protocols for $f$.

**Problem:** For fixed $\varepsilon > 0$, find a sequence of explicit Boolean functions
$f_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$ for which $E_\varepsilon(f_n)$ grows as
$\operatorname{poly}(n)$.

Note that for $\varepsilon \ge 3/4$ a trivial zero-entanglement protocol (Alice flips a fair coin
to either keep $Q$ or forward it to Bob) is $\varepsilon$-sound for every $f$, so the fixed error
parameter $\varepsilon > 0$ must be sufficiently small. By monotonicity in $\varepsilon$, existence
of a polynomial lower bound for some constant $\varepsilon > 0$ is equivalent to the same bound
holding for all sufficiently small $\varepsilon > 0$.

Known results:
- Allerstorfer, Buhrman, May, Speelman and Verduyn Lunel [ABMSVL24] connected $f$-routing to
  conditional disclosure of secrets (CDS) [GIKM00, AV21], obtaining a $2^{O(\sqrt{n \log n})}$
  upper bound on both entanglement and communication for every $f$.
- Bogner [Bo26b, Theorem 1] showed that when only shared entanglement is counted (allowing
  exponentially long messages), $2n + 2$ shared EPR pairs suffice for perfect ($\varepsilon = 0$)
  $f$-routing of every Boolean function $f$, so any entanglement-only lower bound is at most
  linear (`entanglement_cost_of_f_routing.variants.linear_upper_bound`).
- Asadi, Culf and May [ACM24] proved linear lower bounds in the perfectly correct (and one-sided
  perfect) model using non-deterministic rank, including $E_0(\mathrm{EQ}_n) \ge n / 4$ for
  equality (`entanglement_cost_of_f_routing.variants.perfect_equality_lower_bound`).
- Bluhm, Höfer, May, Stasiuk, Verduyn Lunel and Yuen [BHMSVY25] studied reductions among non-local
  quantum computation tasks and proved linear lower bounds for random functions in a restricted
  unitary model.
- Gay, Kerenidis and Wee [GKW15] proved logarithmic lower bounds for classical CDS, adapted to
  quantum CDS by Asadi et al. [AKLMPW25]. Bogner [Bo26a, Lemma 7] proved a robust logarithmic
  entanglement lower bound for $f$-routing of inner product modulo $2$ in the unrestricted CPTP
  model (`entanglement_cost_of_f_routing.variants.inner_product_log_lower_bound`).

*References:*
- Open Quantum Problems, Problem 48:
  <https://oqp.iqoqi.oeaw.ac.at/large-lower-bounds-for-the-entanglement-cost-of-f-routing>
- Formal Conjectures issue #3465:
  <https://github.com/google-deepmind/formal-conjectures/issues/3465>
- [KMS11] A. Kent, W. J. Munro and T. P. Spiller, *Quantum tagging: Authenticating location via
  quantum information and relativistic signaling constraints*, Phys. Rev. A 84, 012326 (2011),
  [DOI](https://doi.org/10.1103/PhysRevA.84.012326),
  [arXiv:1008.2147](https://arxiv.org/abs/1008.2147).
- [BFSS13] H. Buhrman, S. Fehr, C. Schaffner and F. Speelman, *The garden-hose model*,
  ITCS 2013, pp. 145–158, [arXiv:1109.2563](https://arxiv.org/abs/1109.2563).
- [GIKM00] Y. Gertner, Y. Ishai, E. Kushilevitz and T. Malkin, *Protecting data privacy in private
  information retrieval schemes*, J. Comput. Syst. Sci. 60, 592–629 (2000),
  [DOI](https://doi.org/10.1006/jcss.1999.1689).
- [GKW15] R. Gay, I. Kerenidis and H. Wee, *Communication complexity of conditional disclosure of
  secrets and attribute-based encryption*, CRYPTO 2015, pp. 485–502,
  [IACR ePrint 2015/665](https://eprint.iacr.org/2015/665).
- [AV21] B. Applebaum and P. N. Vasudevan, *Placing conditional disclosure of secrets in the
  communication complexity universe*, J. Cryptology 34, 11 (2021),
  [DOI](https://doi.org/10.1007/s00145-021-09376-1),
  [IACR ePrint 2018/1169](https://eprint.iacr.org/2018/1169).
- [ABMSVL24] R. Allerstorfer, H. Buhrman, A. May, F. Speelman and P. Verduyn Lunel, *Relating
  non-local quantum computation to information theoretic cryptography*, Quantum 8, 1387 (2024),
  [DOI](https://doi.org/10.22331/q-2024-06-27-1387),
  [arXiv:2306.16462](https://arxiv.org/abs/2306.16462).
- [ACM24] V. R. Asadi, E. Culf and A. May, *Rank lower bounds on non-local quantum computation*,
  Phys. Rev. A 109, L061304 (2024), [DOI](https://doi.org/10.1103/PhysRevA.109.L061304),
  [arXiv:2402.18647](https://arxiv.org/abs/2402.18647).
- [AKLMPW25] V. R. Asadi, K. Kuroiwa, D. Leung, A. May, S. Pasterski and C. Waddell,
  *Conditional disclosure of secrets with quantum resources*, Quantum 9, 1885 (2025),
  [DOI](https://doi.org/10.22331/q-2025-10-16-1885),
  [arXiv:2404.14491](https://arxiv.org/abs/2404.14491).
- [BHMSVY25] A. Bluhm, S. Höfer, A. May, M. Stasiuk, P. Verduyn Lunel and H. Yuen,
  *A complexity theory for non-local quantum computation*,
  [arXiv:2505.23893](https://arxiv.org/abs/2505.23893) (2025).
- [Bo26a] K. Bogner, *Robust logarithmic entanglement lower bound for $f$-routing*,
  [arXiv:2608.05775](https://arxiv.org/abs/2608.05775) (2026).
- [Bo26b] K. Bogner, *Linear entanglement suffices for $f$-routing*,
  [arXiv:2611.30947](https://arxiv.org/abs/2611.30947) (2026).
-/

@[expose] public section

open Matrix
open scoped Kronecker ComplexOrder

namespace OpenQuantumProblem48

/-! ### Finite-dimensional quantum states, channels, and diamond norm -/

/-- A linear operator on $\mathbb{C}^I$ represented in the computational basis. -/
abbrev Operator (I : Type*) := Matrix I I ℂ

/-- A density matrix is a positive semidefinite complex matrix with trace $1$. -/
def IsDensityMatrix {I : Type*} [Fintype I] (ρ : Operator I) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial trace $\operatorname{tr}_A$ over the left tensor factor. -/
def partialTraceLeft {A B : Type*} [Fintype A] (X : Operator (A × B)) : Operator B :=
  fun i j => ∑ a, X (a, i) (a, j)

/-- The partial trace $\operatorname{tr}_B$ over the right tensor factor. -/
def partialTraceRight {A B : Type*} [Fintype B] (X : Operator (A × B)) : Operator A :=
  fun i j => ∑ b, X (i, b) (j, b)

/-- Partial trace over the left factor as a $\mathbb{C}$-linear map. -/
def partialTraceLeftMap (A B : Type*) [Fintype A] :
    Operator (A × B) →ₗ[ℂ] Operator B where
  toFun := partialTraceLeft
  map_add' X Y := by
    ext i j
    simp [partialTraceLeft, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [partialTraceLeft, Finset.mul_sum]

/-- Partial trace over the right factor as a $\mathbb{C}$-linear map. -/
def partialTraceRightMap (A B : Type*) [Fintype B] :
    Operator (A × B) →ₗ[ℂ] Operator A where
  toFun := partialTraceRight
  map_add' X Y := by
    ext i j
    simp [partialTraceRight, Finset.sum_add_distrib]
  map_smul' c X := by
    ext i j
    simp [partialTraceRight, Finset.mul_sum]

/-- The Choi matrix $\sum_{i,j} E_{ij} \otimes \Phi(E_{ij})$ of a linear map $\Phi$. -/
def choiMatrix {A B : Type*} [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) :
    Operator (A × B) :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A linear map is completely positive if its Choi matrix is positive semidefinite. -/
def IsCompletelyPositive {A B : Type*} [DecidableEq A]
    (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A linear map is trace-preserving if $\operatorname{tr}(\Phi(X)) = \operatorname{tr}(X)$ for
all $X$. -/
def IsTracePreserving {A B : Type*} [Fintype A] [Fintype B]
    (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  ∀ X, (Φ X).trace = X.trace

/-- A quantum channel is a completely positive trace-preserving (CPTP) linear map. -/
def IsQuantumChannel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- The tensor product $\Phi \otimes \Psi$ of two linear superoperators. -/
def tensorMap {A B C D : Type*} [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B]
    (Φ : Operator A →ₗ[ℂ] Operator C) (Ψ : Operator B →ₗ[ℂ] Operator D) :
    Operator (A × B) →ₗ[ℂ] Operator (C × D) where
  toFun X c₁ c₂ :=
    ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      X (a₁, b₁) (a₂, b₂) *
        Φ (Matrix.single a₁ a₂ 1) c₁.1 c₂.1 *
        Ψ (Matrix.single b₁ b₂ 1) c₁.2 c₂.2
  map_add' X Y := by
    ext c₁ c₂
    simp only [Matrix.add_apply, add_mul, Finset.sum_add_distrib]
    rfl
  map_smul' r X := by
    ext c₁ c₂
    change (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      (r * X (a₁, b₁) (a₂, b₂)) *
        Φ (Matrix.single a₁ a₂ 1) c₁.1 c₂.1 *
        Ψ (Matrix.single b₁ b₂ 1) c₁.2 c₂.2) =
      r * ∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
        X (a₁, b₁) (a₂, b₂) *
          Φ (Matrix.single a₁ a₂ 1) c₁.1 c₂.1 *
          Ψ (Matrix.single b₁ b₂ 1) c₁.2 c₂.2
    simp [mul_assoc, Finset.mul_sum]

/-- Reindexing an operator along a bijection of basis indices as a $\mathbb{C}$-linear map. -/
def reindexMap {I J : Type*} (e : I ≃ J) : Operator I →ₗ[ℂ] Operator J where
  toFun X := X.submatrix e.symm e.symm
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The Schatten $1$-norm (trace norm) $\|X\|_1 = \operatorname{tr}\sqrt{X^\dagger X}$. -/
noncomputable def traceNorm {I : Type*} [Fintype I] [DecidableEq I] (X : Operator I) : ℝ :=
  (cfc Real.sqrt (Xᴴ * X)).trace.re

/-- The diamond norm
$\|\Phi\|_\diamond = \sup_{\|X\|_1 \le 1} \|(\mathcal{I}_A \otimes \Phi)(X)\|_1$.
By Kitaev's stabilization theorem (see e.g. Watrous, *Theory of Quantum Information*,
Theorem 3.46), a reference system of the same dimension as the input space $A$ always suffices. -/
noncomputable def diamondNorm {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] (Φ : Operator A →ₗ[ℂ] Operator B) : ℝ :=
  sSup {r : ℝ | ∃ X : Operator (A × A), traceNorm X ≤ 1 ∧
    r = traceNorm (tensorMap LinearMap.id Φ X)}

/-- Conjugation $X \mapsto K X K^\dagger$ by a rectangular matrix $K$. -/
def conjMap {A B : Type*} [Fintype A] (K : Matrix B A ℂ) :
    Operator A →ₗ[ℂ] Operator B where
  toFun X := K * X * Kᴴ
  map_add' X Y := by simp [Matrix.mul_add, Matrix.add_mul]
  map_smul' c X := by simp

/-! ### Basic API and unit tests for channels and norms -/

/-- $\operatorname{tr}_A(X \otimes Y) = (\operatorname{tr} X)\, Y$. -/
@[category test, AMS 15 81]
theorem partialTraceLeft_kronecker {A B : Type*} [Fintype A]
    (X : Operator A) (Y : Operator B) :
    partialTraceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext i j
  simp [partialTraceLeft, Matrix.trace, Finset.sum_mul]

/-- $\operatorname{tr}_B(X \otimes Y) = (\operatorname{tr} Y)\, X$. -/
@[category test, AMS 15 81]
theorem partialTraceRight_kronecker {A B : Type*} [Fintype B]
    (X : Operator A) (Y : Operator B) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [partialTraceRight, Matrix.trace, Finset.mul_sum, mul_comm]

/-- On product operators, $(\Phi \otimes \Psi)(X \otimes Y) = \Phi(X) \otimes \Psi(Y)$. -/
@[category API, AMS 15 81]
theorem tensorMap_kronecker {A B C D : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B]
    (Φ : Operator A →ₗ[ℂ] Operator C) (Ψ : Operator B →ₗ[ℂ] Operator D)
    (X : Operator A) (Y : Operator B) :
    tensorMap Φ Ψ (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y := by
  have hX : X = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ • Matrix.single a₁ a₂ (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single X
  have hY : Y = ∑ b₁ : B, ∑ b₂ : B, Y b₁ b₂ • Matrix.single b₁ b₂ (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single Y
  ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
  change (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      (X ⊗ₖ Y) (a₁, b₁) (a₂, b₂) *
        Φ (Matrix.single a₁ a₂ 1) c₁ c₂ *
        Ψ (Matrix.single b₁ b₂ 1) d₁ d₂) = Φ X c₁ c₂ * Ψ Y d₁ d₂
  have hΦ : Φ X c₁ c₂ = ∑ a₁ : A, ∑ a₂ : A, X a₁ a₂ * Φ (Matrix.single a₁ a₂ 1) c₁ c₂ := by
    conv_lhs => rw [hX]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  have hΨ : Ψ Y d₁ d₂ = ∑ b₁ : B, ∑ b₂ : B, Y b₁ b₂ * Ψ (Matrix.single b₁ b₂ 1) d₁ d₂ := by
    conv_lhs => rw [hY]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  rw [hΦ, hΨ, Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₁ _ => ?_
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a₂ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₁ _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b₂ _ => ?_
  simp only [Matrix.kronecker_apply]
  ring

/-- The tensor product of two identity superoperators is the identity superoperator. -/
@[category test, AMS 15 81]
theorem tensorMap_id_id {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    tensorMap (LinearMap.id : Operator A →ₗ[ℂ] Operator A)
      (LinearMap.id : Operator B →ₗ[ℂ] Operator B) = LinearMap.id := by
  ext X ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
  change (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : B, ∑ b₂ : B,
      X (a₁, b₁) (a₂, b₂) *
        Matrix.single a₁ a₂ (1 : ℂ) c₁ c₂ *
        Matrix.single b₁ b₂ (1 : ℂ) d₁ d₂) = X (c₁, d₁) (c₂, d₂)
  simp [Matrix.single_apply, ite_and]

/-- Conjugation $X \mapsto K X K^\dagger$ by an isometry ($K^\dagger K = I$) is a quantum
channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_conjMap {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (K : Matrix B A ℂ) (hK : Kᴴ * K = 1) :
    IsQuantumChannel (conjMap K) := by
  constructor
  · have hchoi : choiMatrix (conjMap K) =
        Matrix.vecMulVec (fun p : A × B => K p.2 p.1) (star (fun p : A × B => K p.2 p.1)) := by
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      simp [choiMatrix, conjMap, Matrix.mul_apply, Matrix.single_apply,
        Matrix.vecMulVec_apply, Matrix.conjTranspose_apply, ite_and]
    rw [IsCompletelyPositive, hchoi]
    exact Matrix.posSemidef_vecMulVec_self_star _
  · intro X
    rw [conjMap, LinearMap.coe_mk, AddHom.coe_mk, Matrix.trace_mul_cycle, hK, one_mul]

/-- The identity map is a quantum channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_id {A : Type*} [Fintype A] [DecidableEq A] :
    IsQuantumChannel (LinearMap.id : Operator A →ₗ[ℂ] Operator A) := by
  have h : (LinearMap.id : Operator A →ₗ[ℂ] Operator A) = conjMap (1 : Matrix A A ℂ) := by
    ext X i j
    simp [conjMap]
  rw [h]
  exact isQuantumChannel_conjMap 1 (by simp)

/-- The trace norm of the zero operator is $0$. -/
@[category API, AMS 15 47 81]
theorem traceNorm_zero {I : Type*} [Fintype I] [DecidableEq I] :
    traceNorm (0 : Operator I) = 0 := by
  simp [traceNorm]

open scoped MatrixOrder in
/-- The trace norm is nonnegative. -/
@[category API, AMS 15 47 81]
theorem traceNorm_nonneg {I : Type*} [Fintype I] [DecidableEq I] (X : Operator I) :
    0 ≤ traceNorm X := by
  have h0 : (0 : Operator I) ≤ cfc Real.sqrt (Xᴴ * X) :=
    cfc_nonneg fun _ _ => Real.sqrt_nonneg _
  have hpsd : (cfc Real.sqrt (Xᴴ * X)).PosSemidef := Matrix.nonneg_iff_posSemidef.mp h0
  exact (Complex.nonneg_iff.mp hpsd.trace_nonneg).1

/-- The diamond norm of the zero superoperator is $0$. -/
@[category API, AMS 15 47 81]
theorem diamondNorm_zero {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] :
    diamondNorm (0 : Operator A →ₗ[ℂ] Operator B) = 0 := by
  have hzero (X : Operator (A × A)) :
      tensorMap LinearMap.id (0 : Operator A →ₗ[ℂ] Operator B) X = 0 := by
    ext ⟨c₁, d₁⟩ ⟨c₂, d₂⟩
    change (∑ a₁ : A, ∑ a₂ : A, ∑ b₁ : A, ∑ b₂ : A,
      X (a₁, b₁) (a₂, b₂) *
        (LinearMap.id : Operator A →ₗ[ℂ] Operator A) (Matrix.single a₁ a₂ 1) c₁ c₂ *
        (0 : Operator A →ₗ[ℂ] Operator B) (Matrix.single b₁ b₂ 1) d₁ d₂) = 0
    simp
  have hset : {r : ℝ | ∃ X : Operator (A × A), traceNorm X ≤ 1 ∧
      r = traceNorm (tensorMap LinearMap.id (0 : Operator A →ₗ[ℂ] Operator B) X)} = {0} := by
    ext r
    simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨X, -, rfl⟩
      rw [hzero, traceNorm_zero]
    · rintro rfl
      refine ⟨0, by rw [traceNorm_zero]; exact zero_le_one, ?_⟩
      rw [hzero, traceNorm_zero]
  rw [diamondNorm, hset, csSup_singleton]

/-! ### One-round $f$-routing protocols and entanglement cost -/

/-- The wire permutation exchanging Alice's message $M_{A \to B}$ and Bob's message $M_{B \to A}$
between rounds $1$ and $2$. -/
def swapMessagesEquiv (A₁ M₁ M₂ B₂ : Type*) :
    (A₁ × M₁) × (M₂ × B₂) ≃ (A₁ × M₂) × (M₁ × B₂) where
  toFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  invFun p := ((p.1.1, p.2.1), (p.1.2, p.2.2))
  left_inv _ := rfl
  right_inv _ := rfl

/-- Appending the shared resource state $\rho$ on $A_0 \otimes B_0$ to an input operator $\sigma$
on $Q$, reassociated as $(Q \times A_0) \times B_0$. -/
def appendResourceMap {Q A₀ B₀ : Type*} (ρ : Operator (A₀ × B₀)) :
    Operator Q →ₗ[ℂ] Operator ((Q × A₀) × B₀) where
  toFun σ i j := σ i.1.1 j.1.1 * ρ (i.1.2, i.2) (j.1.2, j.2)
  map_add' σ τ := by
    ext i j
    simp only [Matrix.add_apply, add_mul]
    rfl
  map_smul' c σ := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul, mul_assoc]
    rfl

/-- A one-round entanglement-assisted $f$-routing protocol for routing a $d_Q$-dimensional quantum
system $Q$ using classical inputs in $\{0,1\}^n$ and a shared bipartite resource state $\rho$ of
local dimension $d$ (on $\mathbb{C}^d \otimes \mathbb{C}^d$). -/
structure FRoutingProtocol (n dQ d : ℕ) where
  /-- Shared bipartite resource state $\rho$ on $\mathbb{C}^d \otimes \mathbb{C}^d$. -/
  resource : Operator (Fin d × Fin d)
  /-- The resource is a valid density matrix. -/
  resource_valid : IsDensityMatrix resource
  /-- Dimension of Alice's local memory register kept across the communication round. -/
  dimAA : ℕ
  /-- Dimension of the quantum message sent from Alice to Bob. -/
  dimAB : ℕ
  /-- Dimension of the quantum message sent from Bob to Alice. -/
  dimBA : ℕ
  /-- Dimension of Bob's local memory register kept across the communication round. -/
  dimBB : ℕ
  /-- Alice's round-1 channel $\mathcal{V}_x^A : Q A_0 \to A_{\text{keep}} M_{A \to B}$. -/
  aliceRound1 : (Fin n → Bool) →
    Operator (Fin dQ × Fin d) →ₗ[ℂ] Operator (Fin dimAA × Fin dimAB)
  /-- Each $\mathcal{V}_x^A$ is a quantum channel. -/
  aliceRound1_valid : ∀ x, IsQuantumChannel (aliceRound1 x)
  /-- Bob's round-1 channel $\mathcal{V}_y^B : B_0 \to M_{B \to A} B_{\text{keep}}$. -/
  bobRound1 : (Fin n → Bool) →
    Operator (Fin d) →ₗ[ℂ] Operator (Fin dimBA × Fin dimBB)
  /-- Each $\mathcal{V}_y^B$ is a quantum channel. -/
  bobRound1_valid : ∀ y, IsQuantumChannel (bobRound1 y)
  /-- Alice's round-2 decoding channel $\mathcal{W}_x^A : A_{\text{keep}} M_{B \to A} \to Q$. -/
  aliceRound2 : (Fin n → Bool) →
    Operator (Fin dimAA × Fin dimBA) →ₗ[ℂ] Operator (Fin dQ)
  /-- Each $\mathcal{W}_x^A$ is a quantum channel. -/
  aliceRound2_valid : ∀ x, IsQuantumChannel (aliceRound2 x)
  /-- Bob's round-2 decoding channel $\mathcal{W}_y^B : M_{A \to B} B_{\text{keep}} \to Q$. -/
  bobRound2 : (Fin n → Bool) →
    Operator (Fin dimAB × Fin dimBB) →ₗ[ℂ] Operator (Fin dQ)
  /-- Each $\mathcal{W}_y^B$ is a quantum channel. -/
  bobRound2_valid : ∀ y, IsQuantumChannel (bobRound2 y)

namespace FRoutingProtocol

/-- The channel producing the joint mid-protocol state on
$(A_{\text{keep}} M_{B \to A}) \otimes (M_{A \to B} B_{\text{keep}})$ after round $1$ and the
simultaneous message exchange. -/
def midState {n dQ d : ℕ} (P : FRoutingProtocol n dQ d) (x y : Fin n → Bool) :
    Operator (Fin dQ) →ₗ[ℂ]
      Operator ((Fin P.dimAA × Fin P.dimBA) × (Fin P.dimAB × Fin P.dimBB)) :=
  (reindexMap (swapMessagesEquiv (Fin P.dimAA) (Fin P.dimAB) (Fin P.dimBA) (Fin P.dimBB))).comp
    ((tensorMap (P.aliceRound1 x) (P.bobRound1 y)).comp (appendResourceMap P.resource))

/-- The induced channel $\Omega_{xy}^A : Q \to Q$ from the input system $Q$ to Alice's final
output system. Since $\mathcal{W}_y^B$ is trace-preserving, tracing out Bob's output after
$\mathcal{W}_x^A \otimes \mathcal{W}_y^B$ equals applying $\mathcal{W}_x^A$ to Bob's partial
trace of the mid-protocol state. -/
def aliceChannel {n dQ d : ℕ} (P : FRoutingProtocol n dQ d) (x y : Fin n → Bool) :
    Operator (Fin dQ) →ₗ[ℂ] Operator (Fin dQ) :=
  (P.aliceRound2 x).comp
    ((partialTraceRightMap (Fin P.dimAA × Fin P.dimBA) (Fin P.dimAB × Fin P.dimBB)).comp
      (P.midState x y))

/-- The induced channel $\Omega_{xy}^B : Q \to Q$ from the input system $Q$ to Bob's final
output system. -/
def bobChannel {n dQ d : ℕ} (P : FRoutingProtocol n dQ d) (x y : Fin n → Bool) :
    Operator (Fin dQ) →ₗ[ℂ] Operator (Fin dQ) :=
  (P.bobRound2 y).comp
    ((partialTraceLeftMap (Fin P.dimAA × Fin P.dimBA) (Fin P.dimAB × Fin P.dimBB)).comp
      (P.midState x y))

/-- A protocol is *perfectly correct* for $f$ if $\Omega_{xy}^A = \mathcal{I}$ whenever
$f(x, y) = \mathrm{false}$ and $\Omega_{xy}^B = \mathcal{I}$ whenever $f(x, y) = \mathrm{true}$. -/
def IsPerfect {n dQ d : ℕ} (P : FRoutingProtocol n dQ d)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) : Prop :=
  ∀ x y,
    (f x y = false → P.aliceChannel x y = LinearMap.id) ∧
    (f x y = true → P.bobChannel x y = LinearMap.id)

/-- A protocol is *$\varepsilon$-sound* for $f$ if $\|\Omega_{xy}^A - \mathcal{I}\|_\diamond \le
\varepsilon$ whenever $f(x, y) = \mathrm{false}$ and
$\|\Omega_{xy}^B - \mathcal{I}\|_\diamond \le \varepsilon$ whenever $f(x, y) = \mathrm{true}$. -/
def IsSound {n dQ d : ℕ} (P : FRoutingProtocol n dQ d)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) (ε : ℝ) : Prop :=
  ∀ x y,
    (f x y = false → diamondNorm (P.aliceChannel x y - LinearMap.id) ≤ ε) ∧
    (f x y = true → diamondNorm (P.bobChannel x y - LinearMap.id) ≤ ε)

/-- Every valid $f$-routing protocol has positive local resource dimension $d \ge 1$. -/
@[category API, AMS 15 81]
theorem dim_pos {n dQ d : ℕ} (P : FRoutingProtocol n dQ d) : 1 ≤ d := by
  by_contra h
  have hd : d = 0 := by omega
  subst hd
  have htr := P.resource_valid.2
  simp [Matrix.trace] at htr

/-- A perfectly correct protocol is $\varepsilon$-sound for every $\varepsilon \ge 0$. -/
@[category API, AMS 81 94]
theorem IsPerfect.isSound {n dQ d : ℕ} {P : FRoutingProtocol n dQ d}
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool} (hP : P.IsPerfect f)
    {ε : ℝ} (hε : 0 ≤ ε) : P.IsSound f ε := by
  intro x y
  constructor
  · intro hf
    rw [(hP x y).1 hf, sub_self, diamondNorm_zero]
    exact hε
  · intro hf
    rw [(hP x y).2 hf, sub_self, diamondNorm_zero]
    exact hε

/-- Soundness is monotone in the error tolerance $\varepsilon$. -/
@[category API, AMS 81 94]
theorem IsSound.mono {n dQ d : ℕ} {P : FRoutingProtocol n dQ d}
    {f : (Fin n → Bool) → (Fin n → Bool) → Bool} {ε₁ ε₂ : ℝ}
    (hP : P.IsSound f ε₁) (hε : ε₁ ≤ ε₂) : P.IsSound f ε₂ :=
  fun x y => ⟨fun hf => ((hP x y).1 hf).trans hε, fun hf => ((hP x y).2 hf).trans hε⟩

end FRoutingProtocol

/-- The minimum local resource dimension $d$ admitting an $\varepsilon$-sound qubit ($d_Q = 2$)
$f$-routing protocol for $f : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$. -/
noncomputable def minRoutingDim {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (ε : ℝ) : ℕ :=
  sInf {d : ℕ | ∃ P : FRoutingProtocol n 2 d, P.IsSound f ε}

/-- The $\varepsilon$-sound entanglement cost $E_\varepsilon(f) = \log_2 d_{\min}$ (in qubits)
of qubit $f$-routing for $f : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$. -/
noncomputable def entanglementCost {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (ε : ℝ) : ℝ :=
  Real.logb 2 (minRoutingDim f ε : ℝ)

/-- An $\varepsilon$-sound protocol of local dimension $d$ upper bounds $E_\varepsilon(f)$ by
$\log_2 d$. -/
@[category API, AMS 81 94]
theorem entanglementCost_le_of_isSound {n d : ℕ} {f : (Fin n → Bool) → (Fin n → Bool) → Bool}
    {ε : ℝ} (P : FRoutingProtocol n 2 d) (hP : P.IsSound f ε) :
    entanglementCost f ε ≤ Real.logb 2 (d : ℝ) := by
  have hmem : d ∈ {k : ℕ | ∃ Q : FRoutingProtocol n 2 k, Q.IsSound f ε} := ⟨P, hP⟩
  have hle : minRoutingDim f ε ≤ d := Nat.sInf_le hmem
  have hmin_mem : minRoutingDim f ε ∈ {k : ℕ | ∃ Q : FRoutingProtocol n 2 k, Q.IsSound f ε} :=
    Nat.sInf_mem ⟨d, hmem⟩
  obtain ⟨Q, _⟩ := hmin_mem
  have hpos : (0 : ℝ) < (minRoutingDim f ε : ℝ) := Nat.cast_pos.mpr Q.dim_pos
  exact Real.logb_le_logb_of_le (by norm_num) hpos (Nat.cast_le.mpr hle)

/-- The entanglement cost $E_\varepsilon(f)$ is nonnegative. -/
@[category API, AMS 81 94]
theorem entanglementCost_nonneg {n : ℕ} (f : (Fin n → Bool) → (Fin n → Bool) → Bool)
    (ε : ℝ) : 0 ≤ entanglementCost f ε := by
  unfold entanglementCost
  by_cases h : minRoutingDim f ε = 0
  · simp [h]
  · have h1 : (1 : ℝ) ≤ (minRoutingDim f ε : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero h
    exact Real.logb_nonneg (by norm_num) h1

/-- Increasing the error tolerance $\varepsilon$ cannot increase $E_\varepsilon(f)$, provided an
$\varepsilon_1$-sound protocol exists. -/
@[category API, AMS 81 94]
theorem entanglementCost_anti {n : ℕ} {f : (Fin n → Bool) → (Fin n → Bool) → Bool}
    {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂)
    (hex : ∃ d, ∃ P : FRoutingProtocol n 2 d, P.IsSound f ε₁) :
    entanglementCost f ε₂ ≤ entanglementCost f ε₁ := by
  have hsub : {d : ℕ | ∃ P : FRoutingProtocol n 2 d, P.IsSound f ε₁} ⊆
      {d : ℕ | ∃ P : FRoutingProtocol n 2 d, P.IsSound f ε₂} := by
    rintro d ⟨P, hP⟩
    exact ⟨P, hP.mono hε⟩
  have hne₁ : {d : ℕ | ∃ P : FRoutingProtocol n 2 d, P.IsSound f ε₁}.Nonempty := hex
  have hle : minRoutingDim f ε₂ ≤ minRoutingDim f ε₁ :=
    csInf_le_csInf (OrderBot.bddBelow _) hne₁ hsub
  obtain ⟨Q, _⟩ := Nat.sInf_mem (hne₁.mono hsub)
  have hpos : (0 : ℝ) < (minRoutingDim f ε₂ : ℝ) := Nat.cast_pos.mpr Q.dim_pos
  exact Real.logb_le_logb_of_le (by norm_num) hpos (Nat.cast_le.mpr hle)

/-! ### Unit tests: zero entanglement cost for functions depending only on Alice's input -/

/-- The isometry keeping $Q$ in Alice's memory ($|q, 0\rangle \mapsto |q, 0\rangle$). -/
def keepIsometry : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℂ :=
  fun p q => if p = (q.1, 0) then 1 else 0

/-- The isometry sending $Q$ to Bob ($|q, 0\rangle \mapsto |0, q\rangle$). -/
def sendIsometry : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 1) ℂ :=
  fun p q => if p = (0, q.1) then 1 else 0

/-- The trivial isometry $\mathbb{C}^1 \to \mathbb{C}^1 \otimes \mathbb{C}^1$. -/
def unitDupIsometry : Matrix (Fin 1 × Fin 1) (Fin 1) ℂ :=
  fun _ _ => 1

/-- The isometry discarding a trivial $1$-dimensional ancilla ($|q, 0\rangle \mapsto |q\rangle$). -/
def dropUnitIsometry : Matrix (Fin 2) (Fin 2 × Fin 1) ℂ :=
  fun q p => if q = p.1 then 1 else 0

/-- A zero-entanglement ($d = 1$) protocol that perfectly routes any function $f(x, y) = g(x)$
depending only on Alice's input $x$: Alice keeps $Q$ if $g(x) = \mathrm{false}$ and sends $Q$ to
Bob if $g(x) = \mathrm{true}$. -/
def aliceOnlyProtocol {n : ℕ} (g : (Fin n → Bool) → Bool) : FRoutingProtocol n 2 1 where
  resource := 1
  resource_valid := ⟨Matrix.PosSemidef.one, by simp⟩
  dimAA := 2
  dimAB := 2
  dimBA := 1
  dimBB := 1
  aliceRound1 x := if g x then conjMap sendIsometry else conjMap keepIsometry
  aliceRound1_valid x := by
    split_ifs
    · refine isQuantumChannel_conjMap sendIsometry ?_
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases b₁; fin_cases b₂
      simp [sendIsometry, Matrix.mul_apply, Matrix.one_apply, eq_comm]
    · refine isQuantumChannel_conjMap keepIsometry ?_
      ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
      fin_cases b₁; fin_cases b₂
      simp [keepIsometry, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  bobRound1 _ := conjMap unitDupIsometry
  bobRound1_valid _ := by
    refine isQuantumChannel_conjMap unitDupIsometry ?_
    ext a b
    fin_cases a; fin_cases b
    simp [unitDupIsometry, Matrix.mul_apply]
  aliceRound2 _ := conjMap dropUnitIsometry
  aliceRound2_valid _ := by
    refine isQuantumChannel_conjMap dropUnitIsometry ?_
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases b₁; fin_cases b₂
    simp [dropUnitIsometry, Matrix.mul_apply, Matrix.one_apply, eq_comm]
  bobRound2 _ := conjMap dropUnitIsometry
  bobRound2_valid _ := by
    refine isQuantumChannel_conjMap dropUnitIsometry ?_
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases b₁; fin_cases b₂
    simp [dropUnitIsometry, Matrix.mul_apply, Matrix.one_apply, eq_comm]

/-- `aliceOnlyProtocol g` is perfectly correct for $f(x, y) = g(x)$. -/
@[category test, AMS 15 81 94]
theorem aliceOnlyProtocol_isPerfect {n : ℕ} (g : (Fin n → Bool) → Bool) :
    (aliceOnlyProtocol g).IsPerfect (fun x _ => g x) := by
  have happ (σ : Operator (Fin 2)) :
      appendResourceMap (1 : Operator (Fin 1 × Fin 1)) σ =
        (σ ⊗ₖ (1 : Operator (Fin 1))) ⊗ₖ (1 : Operator (Fin 1)) := by
    ext ⟨⟨q₁, a₁⟩, b₁⟩ ⟨⟨q₂, a₂⟩, b₂⟩
    fin_cases a₁; fin_cases a₂; fin_cases b₁; fin_cases b₂
    change σ q₁ q₂ * (1 : Operator (Fin 1 × Fin 1)) (0, 0) (0, 0) = _
    simp
  have hkeep (σ : Operator (Fin 2)) :
      conjMap keepIsometry (σ ⊗ₖ (1 : Operator (Fin 1))) =
        σ ⊗ₖ Matrix.single (0 : Fin 2) 0 (1 : ℂ) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (keepIsometry * (σ ⊗ₖ (1 : Operator (Fin 1))) * keepIsometryᴴ) (a₁, b₁) (a₂, b₂) = _
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [keepIsometry, Matrix.mul_apply, Fintype.sum_prod_type]
  have hsend (σ : Operator (Fin 2)) :
      conjMap sendIsometry (σ ⊗ₖ (1 : Operator (Fin 1))) =
        Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ σ := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    change (sendIsometry * (σ ⊗ₖ (1 : Operator (Fin 1))) * sendIsometryᴴ) (a₁, b₁) (a₂, b₂) = _
    fin_cases a₁ <;> fin_cases b₁ <;> fin_cases a₂ <;> fin_cases b₂ <;>
      simp [sendIsometry, Matrix.mul_apply, Fintype.sum_prod_type]
  have hdup : conjMap unitDupIsometry (1 : Operator (Fin 1)) =
      (1 : Operator (Fin 1)) ⊗ₖ (1 : Operator (Fin 1)) := by
    ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
    fin_cases a₁; fin_cases a₂; fin_cases b₁; fin_cases b₂
    change (unitDupIsometry * (1 : Operator (Fin 1)) * unitDupIsometryᴴ) (0, 0) (0, 0) = _
    simp [unitDupIsometry, Matrix.mul_apply]
  have hswap (X Y : Operator (Fin 2)) (Z W : Operator (Fin 1)) :
      reindexMap (swapMessagesEquiv (Fin 2) (Fin 2) (Fin 1) (Fin 1)) ((X ⊗ₖ Y) ⊗ₖ (Z ⊗ₖ W)) =
        (X ⊗ₖ Z) ⊗ₖ (Y ⊗ₖ W) := by
    ext ⟨⟨a₁, m₂⟩, ⟨m₁, b₂⟩⟩ ⟨⟨a₁', m₂'⟩, ⟨m₁', b₂'⟩⟩
    change ((X ⊗ₖ Y) ⊗ₖ (Z ⊗ₖ W)) ((a₁, m₁), (m₂, b₂)) ((a₁', m₁'), (m₂', b₂')) = _
    simp only [Matrix.kronecker_apply]
    ring
  have hdrop (σ : Operator (Fin 2)) :
      conjMap dropUnitIsometry (σ ⊗ₖ (1 : Operator (Fin 1))) = σ := by
    ext i j
    change (dropUnitIsometry * (σ ⊗ₖ (1 : Operator (Fin 1))) * dropUnitIsometryᴴ) i j = σ i j
    simp [dropUnitIsometry, Matrix.mul_apply, Fintype.sum_prod_type]
  have htr : (Matrix.single (0 : Fin 2) 0 (1 : ℂ) ⊗ₖ (1 : Operator (Fin 1))).trace = 1 := by
    simp [Matrix.trace_kronecker, Matrix.trace_single_eq_same]
  intro x y
  constructor
  · intro hgx
    ext σ i j
    let M : Operator ((Fin 2 × Fin 1) × (Fin 2 × Fin 1)) :=
      (aliceOnlyProtocol g).midState x y σ
    have hmid : M =
        (σ ⊗ₖ (1 : Operator (Fin 1))) ⊗ₖ
          (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ (1 : Operator (Fin 1))) := by
      change reindexMap (swapMessagesEquiv (Fin 2) (Fin 2) (Fin 1) (Fin 1))
        (tensorMap (if g x then conjMap sendIsometry else conjMap keepIsometry)
          (conjMap unitDupIsometry) (appendResourceMap 1 σ)) = _
      rw [ite_eq_right (by simpa using hgx), happ, tensorMap_kronecker, hkeep, hdup, hswap]
    have hch : (aliceOnlyProtocol g).aliceChannel x y σ = σ := by
      change conjMap dropUnitIsometry (partialTraceRight M) = σ
      rw [hmid, partialTraceRight_kronecker, htr, one_smul, hdrop]
    exact congrFun (congrFun hch i) j
  · intro hgx
    ext σ i j
    let M : Operator ((Fin 2 × Fin 1) × (Fin 2 × Fin 1)) :=
      (aliceOnlyProtocol g).midState x y σ
    have hmid : M =
        (Matrix.single (0 : Fin 2) (0 : Fin 2) (1 : ℂ) ⊗ₖ (1 : Operator (Fin 1))) ⊗ₖ
          (σ ⊗ₖ (1 : Operator (Fin 1))) := by
      change reindexMap (swapMessagesEquiv (Fin 2) (Fin 2) (Fin 1) (Fin 1))
        (tensorMap (if g x then conjMap sendIsometry else conjMap keepIsometry)
          (conjMap unitDupIsometry) (appendResourceMap 1 σ)) = _
      rw [ite_eq_left hgx, happ, tensorMap_kronecker, hsend, hdup, hswap]
    have hch : (aliceOnlyProtocol g).bobChannel x y σ = σ := by
      change conjMap dropUnitIsometry (partialTraceLeft M) = σ
      rw [hmid, partialTraceLeft_kronecker, htr, one_smul, hdrop]
    exact congrFun (congrFun hch i) j

/-- Any Boolean function $f(x, y) = g(x)$ depending only on Alice's input has entanglement cost
$E_\varepsilon(f) = 0$ for every $\varepsilon \ge 0$. -/
@[category test, AMS 81 94]
theorem entanglementCost_of_alice_only {n : ℕ} (g : (Fin n → Bool) → Bool)
    {ε : ℝ} (hε : 0 ≤ ε) :
    entanglementCost (fun x _ => g x) ε = 0 := by
  apply le_antisymm _ (entanglementCost_nonneg _ _)
  have h := entanglementCost_le_of_isSound (aliceOnlyProtocol g)
    ((aliceOnlyProtocol_isPerfect g).isSound hε)
  simpa using h

/-- The constant `false` function has entanglement cost $0$ for every $\varepsilon \ge 0$. -/
@[category test, AMS 81 94]
theorem entanglementCost_const_false {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    entanglementCost (fun (_ _ : Fin n → Bool) => false) ε = 0 :=
  entanglementCost_of_alice_only (fun _ => false) hε

/-- The constant `true` function has entanglement cost $0$ for every $\varepsilon \ge 0$. -/
@[category test, AMS 81 94]
theorem entanglementCost_const_true {n : ℕ} {ε : ℝ} (hε : 0 ≤ ε) :
    entanglementCost (fun (_ _ : Fin n → Bool) => true) ε = 0 :=
  entanglementCost_of_alice_only (fun _ => true) hε

/-! ### Standard benchmark Boolean functions -/

/-- The equality function $\mathrm{EQ}_n(x, y) = \mathbf{1}[x = y]$. -/
def eqFunc (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide (x = y)

/-- The inner product modulo $2$ function $\mathrm{IP}_n(x, y) = \bigoplus_{i=1}^n x_i y_i$. -/
def innerProductFunc (n : ℕ) (x y : Fin n → Bool) : Bool :=
  decide ((Finset.univ.filter fun i : Fin n => x i && y i).card % 2 = 1)

/-! ### Open Quantum Problem 48 and known bounds -/

/--
**Open Quantum Problem 48: The entanglement cost of $f$-routing.**

Does there exist a fixed error tolerance $\varepsilon > 0$, a family of Boolean functions
$f_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$, and constants $c > 0$, $C > 0$ such that
$$E_\varepsilon(f_n) \ge C\, n^c$$
for all sufficiently large $n$?

The problem page asks to find an *explicit* family $(f_n)_n$; in the unrestricted CPTP model with
unbounded message dimensions, even the existential question is open. See
`entanglement_cost_of_f_routing.variants.computable` for the computable-family formulation and
`entanglement_cost_of_f_routing.variants.linear` for the optimal linear lower-bound target.
-/
@[category research open, question, AMS 47 68 81 94]
theorem entanglement_cost_of_f_routing :
    ∃ (ε : ℝ), 0 < ε ∧
      ∃ (f : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → Bool)
        (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧
        ∀ n, N ≤ n → C * (n : ℝ) ^ c ≤ entanglementCost (f n) ε := by
  sorry

/--
**Open Quantum Problem 48 (computable family).**

Does there exist a fixed error tolerance $\varepsilon > 0$, a computable Boolean function family
$g : \{0,1\}^* \times \{0,1\}^* \to \{0,1\}$ inducing $f_n(x, y) = g(x, y)$ on $n$-bit strings,
and constants $c > 0$, $C > 0$ such that $E_\varepsilon(f_n) \ge C\, n^c$ for all sufficiently
large $n$?
-/
@[category research open, question, AMS 47 68 81 94]
theorem entanglement_cost_of_f_routing.variants.computable :
    ∃ (ε : ℝ), 0 < ε ∧
      ∃ (g : List Bool × List Bool → Bool), Computable g ∧
        ∃ (c C : ℝ) (N : ℕ), 0 < c ∧ 0 < C ∧
          ∀ n, N ≤ n →
            C * (n : ℝ) ^ c ≤
              entanglementCost (fun (x y : Fin n → Bool) => g (List.ofFn x, List.ofFn y)) ε := by
  sorry

/--
**Open Quantum Problem 48 (linear lower bound).**

Does there exist a fixed error tolerance $\varepsilon > 0$, a family of Boolean functions
$f_n : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$, and a constant $C > 0$ such that
$E_\varepsilon(f_n) \ge C\, n$ for all sufficiently large $n$?

By Bogner's $2n + 2$ upper bound (`entanglement_cost_of_f_routing.variants.linear_upper_bound`),
linear growth in $n$ is the largest possible scaling for entanglement cost alone.
-/
@[category research open, question, AMS 47 68 81 94]
theorem entanglement_cost_of_f_routing.variants.linear :
    ∃ (ε : ℝ), 0 < ε ∧
      ∃ (f : ∀ n : ℕ, (Fin n → Bool) → (Fin n → Bool) → Bool)
        (C : ℝ) (N : ℕ), 0 < C ∧
        ∀ n, N ≤ n → C * (n : ℝ) ≤ entanglementCost (f n) ε := by
  sorry

/--
**Linear entanglement upper bound for every Boolean function** (Bogner [Bo26b, Theorem 1]).

For every $n$ and every Boolean function $f : \{0,1\}^n \times \{0,1\}^n \to \{0,1\}$, there
exists a perfectly correct qubit $f$-routing protocol using $2n + 2$ shared EPR pairs (local
dimension $2^{2n+2}$), hence $E_0(f) \le 2n + 2$. This improves the earlier $2^{O(\sqrt{n \log n})}$
upper bound of Allerstorfer et al. [ABMSVL24] when only shared entanglement is counted.
-/
@[category research solved, AMS 47 68 81 94]
theorem entanglement_cost_of_f_routing.variants.linear_upper_bound (n : ℕ)
    (f : (Fin n → Bool) → (Fin n → Bool) → Bool) :
    ∃ P : FRoutingProtocol n 2 (2 ^ (2 * n + 2)), P.IsPerfect f := by
  sorry

/--
**Linear lower bound for perfect equality $f$-routing** (Asadi, Culf and May [ACM24, Section 5]).

Every perfectly correct ($\varepsilon = 0$) qubit $f$-routing protocol for the equality function
$\mathrm{EQ}_n(x, y) = \mathbf{1}[x = y]$ requires entanglement cost at least $n / 4$.
-/
@[category research solved, AMS 47 68 81 94]
theorem entanglement_cost_of_f_routing.variants.perfect_equality_lower_bound (n : ℕ) :
    (n : ℝ) / 4 ≤ entanglementCost (eqFunc n) 0 := by
  sorry

/--
**Robust logarithmic lower bound for inner product $f$-routing** (Bogner [Bo26a, Lemma 7]).

For every $n \ge 2$ and every $\varepsilon \in [0, 6/25]$, every $\varepsilon$-sound qubit
$f$-routing protocol for inner product modulo $2$ has average entanglement infidelity at most
$\varepsilon / 2 \le 0.12$, and hence requires entanglement cost at least
$\log_2 n - \log_2 \log_2 n - 9$.
-/
@[category research solved, AMS 47 68 81 94]
theorem entanglement_cost_of_f_routing.variants.inner_product_log_lower_bound (n : ℕ)
    (hn : 2 ≤ n) (ε : ℝ) (hε0 : 0 ≤ ε) (hε : ε ≤ 6 / 25) :
    Real.logb 2 (n : ℝ) - Real.logb 2 (Real.logb 2 (n : ℝ)) - 9 ≤
      entanglementCost (innerProductFunc n) ε := by
  sorry

end OpenQuantumProblem48
