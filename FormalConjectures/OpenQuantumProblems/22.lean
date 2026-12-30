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
# Open Quantum Problem 22: Asymptotic cloning is state estimation

Fix an arbitrary probability measure $\mu$ on the pure states of a $d$-dimensional quantum system
$\mathbb{C}^d$. For integers $N \ge 0$ and $M \ge 1$, let $F_{\mathrm{clon}}(N, M)$ be the
optimal average single-copy fidelity achievable by an $N$-to-$M$ quantum cloning channel
$T : \mathcal{L}((\mathbb{C}^d)^{\otimes N}) \to \mathcal{L}((\mathbb{C}^d)^{\otimes M})$,
averaged with respect to $\mu$ and over all $M$ output clones:
$$F_{\mathrm{clon}}(N, M) = \sup_T \int \frac{1}{M} \sum_{k=1}^M
  \operatorname{Tr}\!\left(\rho \,
    \operatorname{Tr}_{\neq k}\!\bigl(T(\rho^{\otimes N})\bigr)\right)
  d\mu(\rho).$$
On the other hand, let $F_{\mathrm{est}}(N)$ be the optimal mean fidelity achievable by measuring
the $N$ input copies with a POVM $\{E_k\}$ and preparing a state $\sigma_k$ conditioned on the
outcome (a measure-and-prepare channel $\Phi(X) = \sum_k \operatorname{Tr}(E_k X)\,\sigma_k$):
$$F_{\mathrm{est}}(N) = \sup_{\{E_k\}, \{\sigma_k\}} \int \sum_k
  \operatorname{Tr}(E_k \rho^{\otimes N}) \operatorname{Tr}(\rho \sigma_k)\, d\mu(\rho).$$

Since discarding one output copy shows $F_{\mathrm{clon}}(N, M + 1) \le F_{\mathrm{clon}}(N, M)$
(proved below as `optimalCloningFidelity_antitone`) and broadcasting the output of a
measure-and-prepare channel yields $F_{\mathrm{est}}(N) \le F_{\mathrm{clon}}(N, M)$
(proved below as `optimalEstimationFidelity_le_optimalCloningFidelity`), the limit
$\lim_{M \to \infty} F_{\mathrm{clon}}(N, M)$ exists and is at least $F_{\mathrm{est}}(N)$.

**Problem:** Does $\lim_{M \to \infty} F_{\mathrm{clon}}(N, M) = F_{\mathrm{est}}(N)$ hold for
every probability measure $\mu$ on pure states of $\mathbb{C}^d$ and every $N$?

**Answer: yes.** Bae and Acín [BA06] proved this by symmetrizing optimal cloners, observing that
the Choi state of the single-clone marginal channel is $M$-extendible, passing to a subsequential
limit as $M \to \infty$ that is infinitely extendible and hence separable by Werner's theorem
[We89], so that the limiting channel is entanglement-breaking and therefore measure-and-prepare.
Shortly after, Chiribella and D'Ariano [CD06] proved the quantitative rate
$|F_{\mathrm{clon}}(N, M) - F_{\mathrm{est}}(N)| \le c / M$ with a constant $c > 0$ depending
only on $d$ (see also [Ch11]). For the unitarily invariant (Haar) prior on pure states of
$\mathbb{C}^d$, the exact values are
$F_{\mathrm{clon}}(N, M) = \frac{M(N + 1) + N(d - 1)}{M(N + d)}$ ($N \le M$) and
$F_{\mathrm{est}}(N) = \frac{N + 1}{N + d}$ [We98, KW99, BM99].

*References:*
- Open Quantum Problems, Problem 22:
  <https://oqp.iqoqi.oeaw.ac.at/asymptotic-cloning-is-state-estimation>
- Open Quantum Problems, Solved Quantum Problems list:
  <https://oqp.iqoqi.oeaw.ac.at/solved-quantum-problems>
- Formal Conjectures issue #3437:
  <https://github.com/google-deepmind/formal-conjectures/issues/3437>
- [KW05] O. Krüger and R. F. Werner, *Some open problems in quantum information theory* (2005),
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166).
- [We89] R. F. Werner, *An application of Bell's inequalities to a quantum state extension
  problem*, Lett. Math. Phys. 17, 359–363 (1989),
  [DOI](https://doi.org/10.1007/BF00399761).
- [We98] R. F. Werner, *Optimal cloning of pure states*, Phys. Rev. A 58, 1827–1832 (1998),
  [arXiv:quant-ph/9804001](https://arxiv.org/abs/quant-ph/9804001).
- [KW99] M. Keyl and R. F. Werner, *Optimal cloning of pure states, judging single clones*,
  J. Math. Phys. 40, 3283–3299 (1999),
  [arXiv:quant-ph/9807010](https://arxiv.org/abs/quant-ph/9807010).
- [BM99] D. Bruß and C. Macchiavello, *Optimal state estimation for $d$-dimensional quantum
  systems*, Phys. Lett. A 253, 249–251 (1999),
  [arXiv:quant-ph/9812016](https://arxiv.org/abs/quant-ph/9812016).
- [BCDM00] D. Bruß, M. Cinchetti, G. M. D'Ariano and C. Macchiavello, *Phase-covariant quantum
  cloning*, Phys. Rev. A 62, 012302 (2000),
  [arXiv:quant-ph/9909046](https://arxiv.org/abs/quant-ph/9909046).
- [BA06] J. Bae and A. Acín, *Asymptotic quantum cloning is state estimation*,
  Phys. Rev. Lett. 97, 030402 (2006),
  [arXiv:quant-ph/0603078](https://arxiv.org/abs/quant-ph/0603078).
- [CD06] G. Chiribella and G. M. D'Ariano, *Quantum information becomes classical when distributed
  to many users*, Phys. Rev. Lett. 97, 250503 (2006),
  [arXiv:quant-ph/0608007](https://arxiv.org/abs/quant-ph/0608007).
- [Ch11] G. Chiribella, *On quantum estimation, quantum cloning and finite quantum de Finetti
  theorems*, in *Theory of Quantum Computation, Communication, and Cryptography*, LNCS 6519,
  9–25 (2011), [arXiv:1010.1875](https://arxiv.org/abs/1010.1875).
-/

@[expose] public section

open Matrix MeasureTheory
open scoped Kronecker ComplexOrder

namespace OpenQuantumProblem22

noncomputable section

/-- A linear operator on $\mathbb{C}^\iota$ represented as a complex square matrix. -/
abbrev Operator (ι : Type*) := Matrix ι ι ℂ

/-- A density matrix is a positive semidefinite complex matrix with trace $1$. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Operator ι) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The rank-one operator $|\psi\rangle\langle\psi|$ associated with a vector
$\psi \in \mathbb{C}^d$. -/
def pureStateMatrix {d : ℕ} (ψ : EuclideanSpace ℂ (Fin d)) : Operator (Fin d) :=
  Matrix.vecMulVec ψ.ofLp (star ψ.ofLp)

/-- A pure state on $\mathbb{C}^d$ is a rank-one projector $|\psi\rangle\langle\psi|$ for a
unit vector $\psi \in \mathbb{C}^d$. -/
def IsPureState {d : ℕ} (ρ : Operator (Fin d)) : Prop :=
  ∃ ψ : EuclideanSpace ℂ (Fin d), ‖ψ‖ = 1 ∧ ρ = pureStateMatrix ψ

/-- The space of pure states on $\mathbb{C}^d$, equipped with the subspace topology and Borel
measurable structure induced from `Operator (Fin d)`. -/
abbrev PureState (d : ℕ) := { ρ : Operator (Fin d) // IsPureState ρ }

/-- The $N$-fold tensor power $\rho^{\otimes N}$ on $(\mathbb{C}^d)^{\otimes N}$, indexed by
`Fin N → Fin d`, with entries $\rho^{\otimes N}(u, v) = \prod_k \rho(u_k, v_k)$. -/
def tensorPow {d : ℕ} (ρ : Operator (Fin d)) (N : ℕ) : Operator (Fin N → Fin d) :=
  fun u v => ∏ k : Fin N, ρ (u k) (v k)

/-- The Choi matrix of a linear map $\Phi : \mathcal{L}(\mathbb{C}^A) \to
\mathcal{L}(\mathbb{C}^B)$, with $(i, j)$ block $\Phi(E_{ij})$. -/
def choiMatrix {A B : Type*} [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) :
    Operator (A × B) :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A linear map between matrix algebras is completely positive if its Choi matrix is positive
semidefinite. -/
def IsCompletelyPositive {A B : Type*} [DecidableEq A] (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  (choiMatrix Φ).PosSemidef

/-- A linear map between matrix algebras is trace-preserving if
$\operatorname{Tr}(\Phi(X)) = \operatorname{Tr}(X)$ for all $X$. -/
def IsTracePreserving {A B : Type*} [Fintype A] [Fintype B] (Φ : Operator A →ₗ[ℂ] Operator B) :
    Prop :=
  ∀ X : Operator A, (Φ X).trace = X.trace

/-- A quantum channel is a completely positive, trace-preserving linear map. -/
def IsQuantumChannel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  IsCompletelyPositive Φ ∧ IsTracePreserving Φ

/-- The reduced operator $\operatorname{Tr}_{\neq k}(Y)$ on the $k$-th output subsystem of an
$M$-partite operator $Y$ on $(\mathbb{C}^d)^{\otimes M}$. -/
def singleCopyMarginal {d M : ℕ} (k : Fin M) :
    Operator (Fin M → Fin d) →ₗ[ℂ] Operator (Fin d) where
  toFun Y a b := ∑ w : { j : Fin M // j ≠ k } → Fin d,
    Y (fun j => if h : j = k then a else w ⟨j, h⟩)
      (fun j => if h : j = k then b else w ⟨j, h⟩)
  map_add' X Y := by
    ext a b
    exact Finset.sum_add_distrib
  map_smul' c X := by
    ext a b
    exact (Finset.mul_sum _ _ _).symm

/-- Permute the $M$ output subsystems of $(\mathbb{C}^d)^{\otimes M}$ by a permutation
$\pi \in S_M$. -/
def permuteCopies {d M : ℕ} (π : Equiv.Perm (Fin M)) :
    Operator (Fin M → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d) where
  toFun Y u v := Y (u ∘ π) (v ∘ π)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Discard the $j$-th subsystem of $(\mathbb{C}^d)^{\otimes (M + 1)}$ by taking its partial
trace. -/
def discardCopy {d M : ℕ} (j : Fin (M + 1)) :
    Operator (Fin (M + 1) → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d) where
  toFun Y u v := ∑ a : Fin d, Y (j.insertNth a u) (j.insertNth a v)
  map_add' X Y := by
    ext u v
    exact Finset.sum_add_distrib
  map_smul' c X := by
    ext u v
    exact (Finset.mul_sum _ _ _).symm

/-- An $N \to M$ cloning channel is *symmetric* (permutation-invariant) if its output is invariant
under all permutations of the $M$ output clones. -/
def IsSymmetricCloner {d N M : ℕ}
    (T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)) : Prop :=
  IsQuantumChannel T ∧ ∀ π : Equiv.Perm (Fin M), (permuteCopies π).comp T = T

/-- A finite POVM on $\mathbb{C}^\iota$ is a family of positive semidefinite operators summing
to the identity. -/
def IsPOVM {ι : Type*} [DecidableEq ι] {r : ℕ} (E : Fin r → Operator ι) : Prop :=
  (∀ k, (E k).PosSemidef) ∧ ∑ k, E k = 1

/-- The measure-and-prepare linear map $\Phi(X) = \sum_k \operatorname{Tr}(E_k X)\, \sigma_k$. -/
def measureAndPrepareChannel {A B : Type*} [Fintype A] {r : ℕ}
    (E : Fin r → Operator A) (σ : Fin r → Operator B) : Operator A →ₗ[ℂ] Operator B where
  toFun X := ∑ k, (E k * X).trace • σ k
  map_add' X Y := by
    simp [mul_add, Matrix.trace_add, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp [Matrix.mul_smul, Matrix.trace_smul, smul_smul, Finset.smul_sum]

/-- A channel is measure-and-prepare (state estimation followed by state preparation) if it has
the form $\Phi(X) = \sum_k \operatorname{Tr}(E_k X)\, \sigma_k$ for a finite POVM $\{E_k\}$ and
density matrices $\{\sigma_k\}$. In finite dimensions, Carathéodory's theorem ensures that finite
POVMs exhaust all measure-and-prepare channels. -/
def IsMeasureAndPrepare {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Operator A →ₗ[ℂ] Operator B) : Prop :=
  ∃ (r : ℕ) (E : Fin r → Operator A) (σ : Fin r → Operator B),
    IsPOVM E ∧ (∀ k, IsDensityMatrix (σ k)) ∧ Φ = measureAndPrepareChannel E σ

/-- The fidelity $\langle \psi | \sigma | \psi \rangle = \operatorname{Tr}(\rho \sigma)$ between
a pure state $\rho = |\psi\rangle\langle\psi|$ and a state $\sigma$. -/
def pureFidelity {d : ℕ} (ρ σ : Operator (Fin d)) : ℝ :=
  (ρ * σ).trace.re

/-- The average single-copy fidelity of an $N \to M$ cloning channel $T$ evaluated on a pure
state $\rho$: $\frac{1}{M} \sum_{k=1}^M \operatorname{Tr}(\rho \operatorname{Tr}_{\neq k}
(T(\rho^{\otimes N})))$. -/
def cloningFidelityAt {d N M : ℕ}
    (T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d))
    (ρ : PureState d) : ℝ :=
  (M : ℝ)⁻¹ * ∑ k : Fin M, pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N)))

/-- The mean single-copy cloning fidelity of $T$ averaged against a probability measure $\mu$ on
pure states. -/
def avgCloningFidelity {d N M : ℕ} (μ : Measure (PureState d))
    (T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)) : ℝ :=
  ∫ ρ, cloningFidelityAt T ρ ∂μ

/-- The optimal average single-copy fidelity $F_{\mathrm{clon}}(N, M)$ for $N \to M$ quantum
cloning with respect to a prior $\mu$ on pure states. -/
def optimalCloningFidelity {d : ℕ} (μ : Measure (PureState d)) (N M : ℕ) : ℝ :=
  sSup { f : ℝ | ∃ T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d),
    IsQuantumChannel T ∧ avgCloningFidelity μ T = f }

/-- The mean estimation fidelity of a single-copy channel $\Phi$ from $N$ copies averaged against
a prior $\mu$ on pure states. -/
def avgEstimationFidelity {d N : ℕ} (μ : Measure (PureState d))
    (Φ : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin d)) : ℝ :=
  ∫ ρ, pureFidelity ρ.1 (Φ (tensorPow ρ.1 N)) ∂μ

/-- The optimal $N$-copy state-estimation fidelity $F_{\mathrm{est}}(N)$ with respect to a prior
$\mu$ on pure states. -/
def optimalEstimationFidelity {d : ℕ} (μ : Measure (PureState d)) (N : ℕ) : ℝ :=
  sSup { f : ℝ | ∃ Φ : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin d),
    IsMeasureAndPrepare Φ ∧ avgEstimationFidelity μ Φ = f }

@[category API, AMS 15 81]
private lemma sq_norm_eq_star_dotProduct {d : ℕ} (v : EuclideanSpace ℂ (Fin d)) :
    ((‖v‖ ^ 2 : ℝ) : ℂ) = star v.ofLp ⬝ᵥ v.ofLp := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Complex.ofReal_sum, Complex.ofReal_pow, dotProduct, Pi.star_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Complex.star_def, Complex.conj_mul']

/-- The action of a unitary $U \in U(d)$ on pure states by conjugation
$\rho \mapsto U \rho U^\dagger$. -/
def unitaryConj {d : ℕ} (U : Matrix.unitaryGroup (Fin d) ℂ) (ρ : PureState d) : PureState d :=
  ⟨U.1 * ρ.1 * star U.1, by
    obtain ⟨ψ, hψ, hρ⟩ := ρ.2
    let φ : EuclideanSpace ℂ (Fin d) := WithLp.toLp 2 (U.1 *ᵥ ψ.ofLp)
    refine ⟨φ, ?_, ?_⟩
    · have hU : star U.1 * U.1 = 1 := Matrix.mem_unitaryGroup_iff'.mp U.2
      have hnorm : ‖φ‖ ^ 2 = ‖ψ‖ ^ 2 := by
        apply Complex.ofReal_injective
        rw [sq_norm_eq_star_dotProduct, sq_norm_eq_star_dotProduct]
        change star (U.1 *ᵥ ψ.ofLp) ⬝ᵥ (U.1 *ᵥ ψ.ofLp) = star ψ.ofLp ⬝ᵥ ψ.ofLp
        rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
          show U.1ᴴ = star U.1 from rfl, hU, Matrix.vecMul_one]
      nlinarith [norm_nonneg φ, norm_nonneg ψ, hψ]
    · ext i j
      simp only [hρ, pureStateMatrix, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply,
        φ, Matrix.mulVec, dotProduct, Matrix.star_apply, star_sum, star_mul]
      rw [Finset.sum_mul]
      conv_lhs => arg 2; ext b; rw [Finset.sum_mul]
      conv_rhs => arg 2; ext a; rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => by ring⟩

/-- A probability measure $\mu$ on the pure states of $\mathbb{C}^d$ is *unitarily invariant*
(the unique Haar/uniform distribution on pure states) if it is preserved by conjugation by every
unitary $U \in U(d)$. -/
def IsUnitaryInvariant {d : ℕ} (μ : Measure (PureState d)) : Prop :=
  ∀ U : Matrix.unitaryGroup (Fin d) ℂ, Measure.map (unitaryConj U) μ = μ

/-! ### Basic API and unit tests -/

@[category API, AMS 15 81, simp]
private lemma singleCopyMarginal_apply {d M : ℕ} (k : Fin M) (Y : Operator (Fin M → Fin d))
    (a b : Fin d) :
    singleCopyMarginal k Y a b = ∑ w : { j : Fin M // j ≠ k } → Fin d,
      Y (fun j => if h : j = k then a else w ⟨j, h⟩)
        (fun j => if h : j = k then b else w ⟨j, h⟩) := rfl

@[category API, AMS 15 81, simp]
private lemma permuteCopies_apply {d M : ℕ} (π : Equiv.Perm (Fin M))
    (Y : Operator (Fin M → Fin d)) (u v : Fin M → Fin d) :
    permuteCopies π Y u v = Y (u ∘ π) (v ∘ π) := rfl

@[category API, AMS 15 81, simp]
private lemma discardCopy_apply {d M : ℕ} (j : Fin (M + 1)) (Y : Operator (Fin (M + 1) → Fin d))
    (u v : Fin M → Fin d) :
    discardCopy j Y u v = ∑ a : Fin d, Y (j.insertNth a u) (j.insertNth a v) := rfl

@[category API, AMS 15 81, simp]
private lemma measureAndPrepareChannel_apply {A B : Type*} [Fintype A] {r : ℕ}
    (E : Fin r → Operator A) (σ : Fin r → Operator B) (X : Operator A) :
    measureAndPrepareChannel E σ X = ∑ k, (E k * X).trace • σ k := rfl

/-- The projector onto a computational basis vector is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_single_diag_one {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι) :
    IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
  refine ⟨?_, Matrix.trace_single_eq_same u (1 : ℂ)⟩
  rw [← Matrix.diagonal_single]
  exact Matrix.posSemidef_diagonal_iff.mpr fun j => by
    by_cases h : u = j <;> simp [h, eq_comm]

/-- Every pure state matrix $|\psi\rangle\langle\psi|$ of a unit vector is an idempotent density
matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_pureStateMatrix {d : ℕ} {ψ : EuclideanSpace ℂ (Fin d)} (hψ : ‖ψ‖ = 1) :
    IsDensityMatrix (pureStateMatrix ψ) ∧
      pureStateMatrix ψ * pureStateMatrix ψ = pureStateMatrix ψ := by
  have htr : star ψ.ofLp ⬝ᵥ ψ.ofLp = 1 := by
    rw [← sq_norm_eq_star_dotProduct, hψ]
    norm_num
  refine ⟨⟨Matrix.posSemidef_vecMulVec_self_star ψ.ofLp, ?_⟩, ?_⟩
  · simpa [pureStateMatrix, Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, dotProduct,
      mul_comm] using htr
  · ext i j
    simp only [pureStateMatrix, Matrix.mul_apply, Matrix.vecMulVec_apply, Pi.star_apply]
    calc
      ∑ k : Fin d, ψ.ofLp i * star (ψ.ofLp k) * (ψ.ofLp k * star (ψ.ofLp j))
          = ψ.ofLp i * (∑ k : Fin d, star (ψ.ofLp k) * ψ.ofLp k) * star (ψ.ofLp j) := by
            simp only [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
      _ = ψ.ofLp i * star (ψ.ofLp j) := by
            change ψ.ofLp i * (star ψ.ofLp ⬝ᵥ ψ.ofLp) * star (ψ.ofLp j) = _
            rw [htr, mul_one]

/-- Every pure state is a density matrix. -/
@[category API, AMS 15 81]
theorem IsPureState.isDensityMatrix {d : ℕ} {ρ : Operator (Fin d)} (hρ : IsPureState ρ) :
    IsDensityMatrix ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := hρ
  exact (isDensityMatrix_pureStateMatrix hψ).1

/-- Every pure state is idempotent ($\rho^2 = \rho$). -/
@[category API, AMS 15 81]
theorem IsPureState.mul_self {d : ℕ} {ρ : Operator (Fin d)} (hρ : IsPureState ρ) :
    ρ * ρ = ρ := by
  obtain ⟨ψ, hψ, rfl⟩ := hρ
  exact (isDensityMatrix_pureStateMatrix hψ).2

/-- The fidelity of a pure state with itself is $1$. -/
@[category test, AMS 15 81]
theorem pureFidelity_self {d : ℕ} {ρ : Operator (Fin d)} (hρ : IsPureState ρ) :
    pureFidelity ρ ρ = 1 := by
  rw [pureFidelity, hρ.mul_self, hρ.isDensityMatrix.2, Complex.one_re]

/-- The product of two positive semidefinite matrices has real nonnegative trace. -/
@[category API, AMS 15 81]
theorem trace_mul_re_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι] {A B : Operator ι}
    (hA : A.PosSemidef) (hB : B.PosSemidef) :
    0 ≤ (A * B).trace.re ∧ (A * B).trace.im = 0 := by
  open scoped MatrixOrder in
  obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hB.nonneg
  rw [hK, ← Matrix.mul_assoc, Matrix.trace_mul_cycle]
  exact (Complex.nonneg_iff.mp (hA.mul_mul_conjTranspose_same K).trace_nonneg).imp_right Eq.symm

/-- For a pure state $\rho$ and density matrix $\sigma$,
$0 \le \operatorname{Tr}(\rho \sigma) \le 1$. -/
@[category API, AMS 15 81]
theorem pureFidelity_mem_Icc {d : ℕ} {ρ σ : Operator (Fin d)} (hρ : IsPureState ρ)
    (hσ : IsDensityMatrix σ) : 0 ≤ pureFidelity ρ σ ∧ pureFidelity ρ σ ≤ 1 := by
  constructor
  · exact (trace_mul_re_nonneg hρ.isDensityMatrix.1 hσ.1).1
  · have h1 : (1 - ρ : Operator (Fin d)).PosSemidef := by
      have hmul : (1 - ρ)ᴴ * (1 - ρ) = 1 - ρ := by
        rw [conjTranspose_sub, conjTranspose_one, hρ.isDensityMatrix.1.isHermitian.eq]
        simp [mul_sub, sub_mul, hρ.mul_self]
      rw [← hmul]
      exact Matrix.posSemidef_conjTranspose_mul_self (1 - ρ)
    have hnn := (trace_mul_re_nonneg h1 hσ.1).1
    rw [sub_mul, one_mul, Matrix.trace_sub, Complex.sub_re, hσ.2, Complex.one_re] at hnn
    exact sub_nonneg.mp hnn

/-- The first tensor power of $\rho$ is $\rho$ itself on one copy. -/
@[category test, AMS 15 81]
theorem tensorPow_one_apply {d : ℕ} (ρ : Operator (Fin d)) (u v : Fin 1 → Fin d) :
    tensorPow ρ 1 u v = ρ (u 0) (v 0) := by
  simp [tensorPow]

/-- The trace of $\rho^{\otimes N}$ is $(\operatorname{Tr} \rho)^N$. -/
@[category API, AMS 15 81]
theorem tensorPow_trace {d : ℕ} (ρ : Operator (Fin d)) (N : ℕ) :
    (tensorPow ρ N).trace = ρ.trace ^ N := by
  simp only [Matrix.trace, Matrix.diag, tensorPow]
  rw [← Fintype.prod_sum (fun (_ : Fin N) (a : Fin d) => ρ a a)]
  simp

/-- Any tensor power of a positive semidefinite matrix is positive semidefinite. -/
@[category API, AMS 15 81]
theorem tensorPow_posSemidef {d : ℕ} {ρ : Operator (Fin d)} (hρ : ρ.PosSemidef) (N : ℕ) :
    (tensorPow ρ N).PosSemidef := by
  induction N with
  | zero =>
    have h : tensorPow ρ 0 = 1 := by
      ext u v
      have huv : u = v := Subsingleton.elim u v
      simp [tensorPow, Matrix.one_apply, huv]
    rw [h]
    exact Matrix.PosSemidef.one
  | succ N ih =>
    let e : (Fin (N + 1) → Fin d) → Fin d × (Fin N → Fin d) := fun u => (u 0, fun i => u i.succ)
    have h : tensorPow ρ (N + 1) = (ρ ⊗ₖ tensorPow ρ N).submatrix e e := by
      ext u v
      simp [tensorPow, Fin.prod_univ_succ, e]
    rw [h]
    exact (hρ.kronecker ih).submatrix e

/-- Any tensor power of a density matrix is a density matrix. -/
@[category API, AMS 15 81]
theorem isDensityMatrix_tensorPow {d : ℕ} {ρ : Operator (Fin d)} (hρ : IsDensityMatrix ρ) (N : ℕ) :
    IsDensityMatrix (tensorPow ρ N) :=
  ⟨tensorPow_posSemidef hρ.1 N, by rw [tensorPow_trace, hρ.2, one_pow]⟩

/-- The single-copy marginal of a positive semidefinite operator is positive semidefinite. -/
@[category API, AMS 15 81]
theorem singleCopyMarginal_posSemidef {d M : ℕ} (k : Fin M) {Y : Operator (Fin M → Fin d)}
    (hY : Y.PosSemidef) : (singleCopyMarginal k Y).PosSemidef := by
  have h : singleCopyMarginal k Y =
      ∑ w : { j : Fin M // j ≠ k } → Fin d,
        Y.submatrix (fun a j => if h : j = k then a else w ⟨j, h⟩)
          (fun a j => if h : j = k then a else w ⟨j, h⟩) := by
    ext a b
    simp [Matrix.sum_apply]
  rw [h]
  exact Matrix.posSemidef_sum _ fun w _ => hY.submatrix _

/-- The single-copy marginal preserves trace. -/
@[category API, AMS 15 81]
theorem singleCopyMarginal_trace {d M : ℕ} (k : Fin M) (Y : Operator (Fin M → Fin d)) :
    (singleCopyMarginal k Y).trace = Y.trace := by
  classical
  simp only [Matrix.trace, Matrix.diag, singleCopyMarginal_apply]
  let e : Fin d × ({ j : Fin M // j ≠ k } → Fin d) ≃ (Fin M → Fin d) :=
    { toFun := fun p j => if h : j = k then p.1 else p.2 ⟨j, h⟩
      invFun := fun u => (u k, fun j => u j.1)
      left_inv := fun ⟨a, w⟩ => by
        ext
        · simp
        · rename_i j
          simp [j.2]
      right_inv := fun u => by
        ext j
        by_cases h : j = k <;> simp [h] }
  rw [← Fintype.sum_prod_type']
  exact Fintype.sum_equiv e _ _ fun _ => rfl

/-- Each single-copy marginal of $\rho^{\otimes M}$ for a trace-one operator $\rho$ is $\rho$. -/
@[category API, AMS 15 81]
theorem singleCopyMarginal_tensorPow {d M : ℕ} (k : Fin M) {ρ : Operator (Fin d)}
    (hρ : ρ.trace = 1) : singleCopyMarginal k (tensorPow ρ M) = ρ := by
  ext a b
  simp only [singleCopyMarginal_apply, tensorPow]
  have hterm (w : { j : Fin M // j ≠ k } → Fin d) :
      (∏ j : Fin M, ρ (if h : j = k then a else w ⟨j, h⟩)
          (if h : j = k then b else w ⟨j, h⟩)) =
        ρ a b * ∏ j : { j : Fin M // j ≠ k }, ρ (w j) (w j) := by
    rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ k)]
    simp only [↓reduceDIte]
    congr 1
    refine Finset.prod_bij (fun j hj => ⟨j, Finset.ne_of_mem_erase hj⟩)
      (fun _ _ => Finset.mem_univ _)
      (fun _ _ _ _ h => congrArg Subtype.val h)
      (fun j _ => ⟨j.1, Finset.mem_erase.mpr ⟨j.2, Finset.mem_univ _⟩, rfl⟩)
      (fun j hj => ?_)
    have hne : j ≠ k := Finset.ne_of_mem_erase hj
    simp [hne]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [← Fintype.prod_sum (fun (_ : { j : Fin M // j ≠ k }) (c : Fin d) => ρ c c)]
  change ρ a b * ∏ _ : { j : Fin M // j ≠ k }, ρ.trace = ρ a b
  rw [hρ]
  simp

/-- The identity map is a quantum channel. -/
@[category test, AMS 15 81]
theorem isQuantumChannel_id {ι : Type*} [Fintype ι] [DecidableEq ι] :
    IsQuantumChannel (LinearMap.id : Operator ι →ₗ[ℂ] Operator ι) := by
  refine ⟨?_, fun _ => rfl⟩
  let v : ι × ι → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have h : choiMatrix (LinearMap.id : Operator ι →ₗ[ℂ] Operator ι) =
      Matrix.vecMulVec v (star v) := by
    ext ⟨i, a⟩ ⟨j, b⟩
    by_cases hi : i = a <;> by_cases hj : j = b <;>
      simp [choiMatrix, Matrix.vecMulVec_apply, v, hi, hj]
  rw [IsCompletelyPositive, h]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- A completely positive map sends positive semidefinite operators to positive semidefinite
operators. -/
@[category API, AMS 15 81]
theorem IsCompletelyPositive.posSemidef {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {Φ : Operator A →ₗ[ℂ] Operator B} (hΦ : IsCompletelyPositive Φ)
    {X : Operator A} (hX : X.PosSemidef) : (Φ X).PosSemidef := by
  have hX_sum : X = ∑ i : A, ∑ j : A, X i j • Matrix.single i j (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single X
  have hΦ_apply (a b : B) :
      Φ X a b = ∑ i : A, ∑ j : A, X i j * choiMatrix Φ (i, a) (j, b) := by
    conv_lhs => rw [hX_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiMatrix]
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun w => ?_⟩
  · ext a b
    rw [Matrix.conjTranspose_apply, hΦ_apply, hΦ_apply, star_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [star_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [star_mul]
    have hXh : star (X i j) = X j i := by
      simpa [Matrix.conjTranspose_apply] using congrFun (congrFun hX.isHermitian.eq j) i
    have hCh : star (choiMatrix Φ (i, b) (j, a)) = choiMatrix Φ (j, a) (i, b) := by
      simpa [Matrix.conjTranspose_apply] using
        congrFun (congrFun hΦ.isHermitian.eq (j, a)) (i, b)
    rw [hXh, hCh, mul_comm]
  · open scoped MatrixOrder in
    obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hX.nonneg
    have hK_apply (i j : A) : X i j = ∑ r : A, star (K r i) * K r j := by
      rw [hK, Matrix.star_eq_conjTranspose, Matrix.mul_apply]
      rfl
    have hquad : star w ⬝ᵥ (Φ X *ᵥ w) =
        ∑ r : A, star (fun p : A × B => K r p.1 * w p.2) ⬝ᵥ
          (choiMatrix Φ *ᵥ fun p : A × B => K r p.1 * w p.2) := by
      have hL : star w ⬝ᵥ (Φ X *ᵥ w) =
          ∑ a : B, ∑ b : B, ∑ i : A, ∑ j : A, ∑ r : A,
            star (w a) * (star (K r i) * K r j * choiMatrix Φ (i, a) (j, b)) * w b := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hΦ_apply, hK_apply, Finset.mul_sum,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
          Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun r _ => by ring
      have hR : (∑ r : A, star (fun p : A × B => K r p.1 * w p.2) ⬝ᵥ
            (choiMatrix Φ *ᵥ fun p : A × B => K r p.1 * w p.2)) =
          ∑ r : A, ∑ i : A, ∑ a : B, ∑ j : A, ∑ b : B,
            star (w a) * (star (K r i) * K r j * choiMatrix Φ (i, a) (j, b)) * w b := by
        simp only [dotProduct, Matrix.mulVec, Pi.star_apply, Fintype.sum_prod_type, Finset.mul_sum,
          star_mul]
        refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun i _ =>
          Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun j _ =>
            Finset.sum_congr rfl fun b _ => by ring
      rw [hL, hR]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; arg 2; ext i; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; arg 2; ext b; rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => ?_
      conv_lhs =>
        arg 2; ext a; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
    rw [hquad]
    exact Finset.sum_nonneg fun r _ => hΦ.dotProduct_mulVec_nonneg _

/-- Every quantum channel maps density matrices to density matrices. -/
@[category API, AMS 15 81]
theorem IsQuantumChannel.isDensityMatrix {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    [DecidableEq B] {Φ : Operator A →ₗ[ℂ] Operator B} (hΦ : IsQuantumChannel Φ)
    {X : Operator A} (hX : IsDensityMatrix X) : IsDensityMatrix (Φ X) :=
  ⟨hΦ.1.posSemidef hX.1, by rw [hΦ.2, hX.2]⟩

/-- The Choi matrix of a measure-and-prepare map is $\sum_k E_k^\intercal \otimes \sigma_k$. -/
@[category API, AMS 15 81]
theorem choiMatrix_measureAndPrepareChannel {A B : Type*} [Fintype A] [DecidableEq A] {r : ℕ}
    (E : Fin r → Operator A) (σ : Fin r → Operator B) :
    choiMatrix (measureAndPrepareChannel E σ) = ∑ k, (E k)ᵀ ⊗ₖ σ k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [choiMatrix, measureAndPrepareChannel_apply, Matrix.sum_apply, Matrix.smul_apply,
    smul_eq_mul, kronecker_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.single_apply, ite_and]

/-- Every measure-and-prepare map associated with a POVM and density matrices is a quantum
channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_measureAndPrepare {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    {Φ : Operator A →ₗ[ℂ] Operator B} (hΦ : IsMeasureAndPrepare Φ) : IsQuantumChannel Φ := by
  obtain ⟨r, E, σ, ⟨hEpos, hEsum⟩, hσ, rfl⟩ := hΦ
  constructor
  · rw [IsCompletelyPositive, choiMatrix_measureAndPrepareChannel]
    exact Matrix.posSemidef_sum _ fun k _ => (hEpos k).transpose.kronecker (hσ k).1
  · intro X
    simp only [measureAndPrepareChannel_apply, Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul]
    simp_rw [(hσ _).2, mul_one, ← Matrix.trace_sum, ← Finset.sum_mul, hEsum, one_mul]

/-- The pure-state fidelity of a measure-and-prepare channel expands as the sum over POVM
outcomes $\sum_k \operatorname{Tr}(E_k \rho^{\otimes N}) \operatorname{Tr}(\rho \sigma_k)$. -/
@[category API, AMS 15 81]
theorem pureFidelity_measureAndPrepareChannel {d N r : ℕ}
    {E : Fin r → Operator (Fin N → Fin d)} {σ : Fin r → Operator (Fin d)}
    (hE : ∀ k, (E k).PosSemidef) (hσ : ∀ k, IsDensityMatrix (σ k)) (ρ : PureState d) :
    pureFidelity ρ.1 (measureAndPrepareChannel E σ (tensorPow ρ.1 N)) =
      ∑ k : Fin r, (E k * tensorPow ρ.1 N).trace.re * pureFidelity ρ.1 (σ k) := by
  simp only [pureFidelity, measureAndPrepareChannel_apply, Finset.mul_sum, Matrix.mul_smul,
    Matrix.trace_sum, Matrix.trace_smul, smul_eq_mul, Complex.re_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  have h1 := (trace_mul_re_nonneg (hE k) (tensorPow_posSemidef ρ.2.isDensityMatrix.1 N)).2
  have h2 := (trace_mul_re_nonneg ρ.2.isDensityMatrix.1 (hσ k).1).2
  simp [Complex.mul_re, h1, h2]

/-- Broadcasting the output of a measure-and-prepare protocol across $M$ copies produces a
symmetric $N \to M$ cloning channel. -/
def broadcastMeasureAndPrepare {d N M r : ℕ}
    (E : Fin r → Operator (Fin N → Fin d)) (σ : Fin r → Operator (Fin d)) :
    Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d) :=
  measureAndPrepareChannel E (fun k => tensorPow (σ k) M)

/-- Broadcasting a measure-and-prepare protocol gives a symmetric $N \to M$ cloning channel. -/
@[category API, AMS 15 81]
theorem isSymmetricCloner_broadcastMeasureAndPrepare {d N M r : ℕ}
    {E : Fin r → Operator (Fin N → Fin d)} {σ : Fin r → Operator (Fin d)}
    (hE : IsPOVM E) (hσ : ∀ k, IsDensityMatrix (σ k)) :
    IsSymmetricCloner (broadcastMeasureAndPrepare (M := M) E σ) := by
  refine ⟨isQuantumChannel_measureAndPrepare
    ⟨r, E, fun k => tensorPow (σ k) M, hE, fun k => isDensityMatrix_tensorPow (hσ k) M, rfl⟩, ?_⟩
  intro π
  ext X u v
  simp only [LinearMap.comp_apply, permuteCopies_apply, broadcastMeasureAndPrepare,
    measureAndPrepareChannel_apply, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, tensorPow]
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  exact Fintype.prod_equiv π (fun i => σ k (u (π i)) (v (π i))) (fun i => σ k (u i) (v i))
    fun _ => rfl

/-- Every single-copy marginal of a broadcasted measure-and-prepare channel recovers the original
measure-and-prepare channel. -/
@[category API, AMS 15 81]
theorem singleCopyMarginal_broadcastMeasureAndPrepare {d N M r : ℕ} (j : Fin M)
    {E : Fin r → Operator (Fin N → Fin d)} {σ : Fin r → Operator (Fin d)}
    (hσ : ∀ k, IsDensityMatrix (σ k)) (X : Operator (Fin N → Fin d)) :
    singleCopyMarginal j (broadcastMeasureAndPrepare (M := M) E σ X) =
      measureAndPrepareChannel E σ X := by
  simp only [broadcastMeasureAndPrepare, measureAndPrepareChannel_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [singleCopyMarginal_tensorPow j (hσ k).2]

/-- A broadcasted measure-and-prepare channel achieves the same mean cloning fidelity as its
estimation fidelity (for any $M \ge 1$). -/
@[category API, AMS 15 81]
theorem avgCloningFidelity_broadcastMeasureAndPrepare {d N M r : ℕ} (hM : 1 ≤ M)
    (μ : Measure (PureState d))
    {E : Fin r → Operator (Fin N → Fin d)} {σ : Fin r → Operator (Fin d)}
    (hσ : ∀ k, IsDensityMatrix (σ k)) :
    avgCloningFidelity μ (broadcastMeasureAndPrepare (M := M) E σ) =
      avgEstimationFidelity μ (measureAndPrepareChannel E σ) := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [avgCloningFidelity, avgEstimationFidelity, cloningFidelityAt]
  congr 1 with ρ
  simp_rw [singleCopyMarginal_broadcastMeasureAndPrepare _ hσ, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, inv_mul_cancel_left₀ hM0]

/-- The set of pure states on $\mathbb{C}^d$ is compact. -/
@[category API, AMS 15 81]
theorem isCompact_setOf_isPureState (d : ℕ) :
    IsCompact { ρ : Operator (Fin d) | IsPureState ρ } := by
  have hcont : Continuous (pureStateMatrix (d := d)) := by
    refine continuous_pi fun i => continuous_pi fun j => ?_
    exact (EuclideanSpace.proj i).continuous.mul
      (continuous_star.comp (EuclideanSpace.proj j).continuous)
  have heq : { ρ : Operator (Fin d) | IsPureState ρ } =
      pureStateMatrix '' Metric.sphere (0 : EuclideanSpace ℂ (Fin d)) 1 := by
    ext ρ
    simp [IsPureState, eq_comm]
  rw [heq]
  exact (isCompact_sphere (0 : EuclideanSpace ℂ (Fin d)) 1).image hcont

/-- The pure-state fidelity function of any $N \to M$ cloning channel is continuous on pure
states. -/
@[category API, AMS 15 81]
theorem continuous_cloningFidelityAt {d N M : ℕ}
    (T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)) :
    Continuous (cloningFidelityAt T) := by
  have hT : Continuous T := LinearMap.continuous_of_finiteDimensional T
  have hpow : Continuous (fun ρ : Operator (Fin d) => tensorPow ρ N) := by
    refine continuous_pi fun u => continuous_pi fun v => ?_
    change Continuous (fun ρ : Operator (Fin d) => ∏ k : Fin N, ρ (u k) (v k))
    fun_prop
  have hm (k : Fin M) : Continuous (singleCopyMarginal (d := d) k) :=
    LinearMap.continuous_of_finiteDimensional _
  have hterm (k : Fin M) :
      Continuous (fun ρ : PureState d =>
        pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N)))) := by
    have hmul : Continuous (fun ρ : PureState d =>
        ρ.1 * singleCopyMarginal k (T (tensorPow ρ.1 N))) :=
      continuous_subtype_val.mul ((hm k).comp (hT.comp (hpow.comp continuous_subtype_val)))
    have htr : Continuous (fun X : Operator (Fin d) => X.trace) := by
      change Continuous (fun X : Operator (Fin d) => ∑ a : Fin d, X a a)
      fun_prop
    exact Complex.continuous_re.comp (htr.comp hmul)
  unfold cloningFidelityAt
  fun_prop

/-- For any quantum channel $T$ and $M \ge 1$, the single-copy cloning fidelity lies in $[0, 1]$. -/
@[category API, AMS 15 81]
theorem cloningFidelityAt_mem_Icc {d N M : ℕ} (hM : 1 ≤ M)
    {T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)} (hT : IsQuantumChannel T)
    (ρ : PureState d) :
    0 ≤ cloningFidelityAt T ρ ∧ cloningFidelityAt T ρ ≤ 1 := by
  have hMpos : (0 : ℝ) < M := Nat.cast_pos.mpr (by omega)
  have hterm (k : Fin M) :
      0 ≤ pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N))) ∧
        pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N))) ≤ 1 := by
    have hD : IsDensityMatrix (singleCopyMarginal k (T (tensorPow ρ.1 N))) := by
      have hTD := hT.isDensityMatrix (isDensityMatrix_tensorPow ρ.2.isDensityMatrix N)
      exact ⟨singleCopyMarginal_posSemidef k hTD.1, by rw [singleCopyMarginal_trace, hTD.2]⟩
    exact pureFidelity_mem_Icc ρ.2 hD
  refine ⟨mul_nonneg (inv_nonneg.mpr hMpos.le) (Finset.sum_nonneg fun k _ => (hterm k).1), ?_⟩
  rw [cloningFidelityAt, inv_mul_le_iff₀ hMpos, mul_one]
  calc
    ∑ k : Fin M, pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N)))
        ≤ ∑ _k : Fin M, (1 : ℝ) := Finset.sum_le_sum fun k _ => (hterm k).2
    _ = M := by simp

/-- Every cloning channel has average cloning fidelity in $[0, 1]$. -/
@[category API, AMS 15 81]
theorem avgCloningFidelity_mem_Icc {d N M : ℕ} (hM : 1 ≤ M)
    (μ : Measure (PureState d)) [IsProbabilityMeasure μ]
    {T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)} (hT : IsQuantumChannel T) :
    0 ≤ avgCloningFidelity μ T ∧ avgCloningFidelity μ T ≤ 1 := by
  have : CompactSpace (PureState d) := isCompact_iff_compactSpace.mp (isCompact_setOf_isPureState d)
  have hint : Integrable (cloningFidelityAt T) μ :=
    (continuous_cloningFidelityAt T).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  constructor
  · exact integral_nonneg fun ρ => (cloningFidelityAt_mem_Icc hM hT ρ).1
  · calc
      ∫ ρ, cloningFidelityAt T ρ ∂μ ≤ ∫ _ρ, (1 : ℝ) ∂μ :=
        integral_mono hint (integrable_const 1) fun ρ => (cloningFidelityAt_mem_Icc hM hT ρ).2
      _ = 1 := by simp

/-- For $d \ge 1$, the set of achievable cloning fidelities is bounded above by $1$ and nonempty,
so $F_{\mathrm{clon}}(N, M) \le 1$. -/
@[category API, AMS 15 81]
theorem optimalCloningFidelity_le_one {d N M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (μ : Measure (PureState d)) [IsProbabilityMeasure μ] :
    optimalCloningFidelity μ N M ≤ 1 := by
  have hne : { f : ℝ | ∃ T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d),
      IsQuantumChannel T ∧ avgCloningFidelity μ T = f }.Nonempty := by
    let e0 : Fin d := ⟨0, by omega⟩
    exact ⟨_, broadcastMeasureAndPrepare (M := M)
      (fun _ : Fin 1 => (1 : Operator (Fin N → Fin d))) (fun _ => Matrix.single e0 e0 1),
      (isSymmetricCloner_broadcastMeasureAndPrepare
        ⟨fun _ => Matrix.PosSemidef.one, by simp⟩ (fun _ => isDensityMatrix_single_diag_one e0)).1,
      rfl⟩
  exact csSup_le hne fun f ⟨T, hT, hf⟩ => hf ▸ (avgCloningFidelity_mem_Icc hM μ hT).2

/-- State estimation with re-preparation is a particular cloning strategy, so
$F_{\mathrm{est}}(N) \le F_{\mathrm{clon}}(N, M)$ for all $M \ge 1$. -/
@[category API, AMS 15 81 94]
theorem optimalEstimationFidelity_le_optimalCloningFidelity {d N M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (μ : Measure (PureState d)) [IsProbabilityMeasure μ] :
    optimalEstimationFidelity μ N ≤ optimalCloningFidelity μ N M := by
  have hne : { f : ℝ | ∃ Φ : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin d),
      IsMeasureAndPrepare Φ ∧ avgEstimationFidelity μ Φ = f }.Nonempty := by
    let e0 : Fin d := ⟨0, by omega⟩
    exact ⟨_, measureAndPrepareChannel (fun _ : Fin 1 => (1 : Operator (Fin N → Fin d)))
      (fun _ => Matrix.single e0 e0 1),
      ⟨1, _, _, ⟨fun _ => Matrix.PosSemidef.one, by simp⟩,
        fun _ => isDensityMatrix_single_diag_one e0, rfl⟩, rfl⟩
  have hbdd : BddAbove { f : ℝ | ∃ T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d),
      IsQuantumChannel T ∧ avgCloningFidelity μ T = f } :=
    ⟨1, fun f ⟨T, hT, hf⟩ => hf ▸ (avgCloningFidelity_mem_Icc hM μ hT).2⟩
  refine csSup_le_csSup hbdd hne fun f ⟨Φ, hΦ, hf⟩ => ?_
  obtain ⟨r, E, σ, hE, hσ, rfl⟩ := hΦ
  refine ⟨broadcastMeasureAndPrepare (M := M) E σ,
    (isSymmetricCloner_broadcastMeasureAndPrepare hE hσ).1, ?_⟩
  rw [avgCloningFidelity_broadcastMeasureAndPrepare hM μ hσ, hf]

/-- Discarding the $j$-th copy of an $(M + 1)$-copy channel produces a valid $M$-copy channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_discardCopy_comp {d N M : ℕ} (j : Fin (M + 1))
    {T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin (M + 1) → Fin d)}
    (hT : IsQuantumChannel T) :
    IsQuantumChannel ((discardCopy j).comp T) := by
  constructor
  · have hchoi : choiMatrix ((discardCopy j).comp T) =
        ∑ a : Fin d, (choiMatrix T).submatrix
          (fun p => (p.1, j.insertNth a p.2)) (fun p => (p.1, j.insertNth a p.2)) := by
      ext ⟨i, u⟩ ⟨i', v⟩
      simp [choiMatrix, Matrix.sum_apply]
    rw [IsCompletelyPositive, hchoi]
    exact Matrix.posSemidef_sum _ fun a _ => hT.1.submatrix _
  · intro X
    simp only [LinearMap.comp_apply, Matrix.trace, Matrix.diag, discardCopy_apply]
    let e : (Fin M → Fin d) × Fin d ≃ (Fin (M + 1) → Fin d) :=
      { toFun := fun p => j.insertNth p.2 p.1
        invFun := fun w => (fun i => w (j.succAbove i), w j)
        left_inv := fun ⟨u, a⟩ =>
          Prod.ext (funext fun i => Fin.insertNth_apply_succAbove (α := fun _ => Fin d) j a u i)
            (Fin.insertNth_apply_same (α := fun _ => Fin d) j a u)
        right_inv := fun w => funext fun k => by
          by_cases hkj : k = j
          · rw [hkj]
            exact Fin.insertNth_apply_same (α := fun _ => Fin d) j (w j) _
          · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj
            exact Fin.insertNth_apply_succAbove (α := fun _ => Fin d) j (w j) _ m }
    rw [← Fintype.sum_prod_type']
    calc
      ∑ p : (Fin M → Fin d) × Fin d, T X (j.insertNth p.2 p.1) (j.insertNth p.2 p.1)
          = ∑ w : Fin (M + 1) → Fin d, T X w w := Fintype.sum_equiv e _ _ fun _ => rfl
      _ = (T X).trace := rfl
      _ = X.trace := hT.2 X

/-- Taking the $i$-th single-copy marginal after discarding copy $j$ is the
$(j.\text{succAbove } i)$-th single-copy marginal. -/
@[category API, AMS 15 81]
theorem singleCopyMarginal_discardCopy {d M : ℕ} (j : Fin (M + 1)) (i : Fin M)
    (Y : Operator (Fin (M + 1) → Fin d)) :
    singleCopyMarginal i (discardCopy j Y) = singleCopyMarginal (j.succAbove i) Y := by
  classical
  ext a b
  simp only [singleCopyMarginal_apply, discardCopy_apply]
  let g : ({ m : Fin (M + 1) // m ≠ j.succAbove i } → Fin d) →
      ({ m : Fin M // m ≠ i } → Fin d) × Fin d :=
    fun w =>
      (fun m => w ⟨j.succAbove m.1, fun h => m.2 (j.succAbove_right_injective h)⟩,
       w ⟨j, (j.succAbove_ne i).symm⟩)
  have hg_inj : Function.Injective g := by
    intro w₁ w₂ h
    funext ⟨k, hk⟩
    by_cases hkj : k = j
    · subst hkj
      exact congrArg Prod.snd h
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj
      have hmi : m ≠ i := fun hEq => hk (congrArg j.succAbove hEq)
      exact congrFun (congrArg Prod.fst h) ⟨m, hmi⟩
  have hg_card : Fintype.card ({ m : Fin (M + 1) // m ≠ j.succAbove i } → Fin d) =
      Fintype.card (({ m : Fin M // m ≠ i } → Fin d) × Fin d) := by
    simp only [Fintype.card_fun, Fintype.card_prod, Fintype.card_subtype_compl,
      Fintype.card_subtype_eq, Fintype.card_fin]
    have hM : 1 ≤ M := Nat.pos_of_ne_zero (Fin.pos i).ne'
    rw [← pow_succ, Nat.sub_add_cancel hM, Nat.add_sub_cancel]
  let e : ({ m : Fin (M + 1) // m ≠ j.succAbove i } → Fin d) ≃
      ({ m : Fin M // m ≠ i } → Fin d) × Fin d :=
    Equiv.ofBijective g ((Fintype.bijective_iff_injective_and_card g).mpr ⟨hg_inj, hg_card⟩)
  rw [← Fintype.sum_prod_type']
  refine (Fintype.sum_equiv e _ _ fun w => ?_).symm
  congr 1
  · funext k
    by_cases hkj : k = j
    · rw [hkj]
      simp [e, g, (j.succAbove_ne i).symm]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj
      by_cases hm : m = i
      · subst hm
        simp [e, g, Fin.insertNth_apply_succAbove (α := fun _ => Fin d)]
      · have hne : j.succAbove m ≠ j.succAbove i := fun h => hm (j.succAbove_right_injective h)
        simp [e, g, hm, hne, Fin.insertNth_apply_succAbove (α := fun _ => Fin d)]
  · funext k
    by_cases hkj : k = j
    · rw [hkj]
      simp [e, g, (j.succAbove_ne i).symm]
    · obtain ⟨m, rfl⟩ := Fin.exists_succAbove_eq hkj
      by_cases hm : m = i
      · subst hm
        simp [e, g, Fin.insertNth_apply_succAbove (α := fun _ => Fin d)]
      · have hne : j.succAbove m ≠ j.succAbove i := fun h => hm (j.succAbove_right_injective h)
        simp [e, g, hm, hne, Fin.insertNth_apply_succAbove (α := fun _ => Fin d)]

/-- The uniform average over discarding each of the $M + 1$ output copies. -/
def avgDiscard {d M : ℕ} :
    Operator (Fin (M + 1) → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d) :=
  (((M + 1 : ℕ) : ℂ)⁻¹) • ∑ j : Fin (M + 1), discardCopy j

/-- Composing an $N \to (M + 1)$ cloning channel with `avgDiscard` yields an $N \to M$ cloning
channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_avgDiscard_comp {d N M : ℕ}
    {T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin (M + 1) → Fin d)}
    (hT : IsQuantumChannel T) :
    IsQuantumChannel (avgDiscard.comp T) := by
  have hM1 : (((M + 1 : ℕ) : ℂ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  constructor
  · have hchoi : choiMatrix (avgDiscard.comp T) =
        (((M + 1 : ℕ) : ℂ)⁻¹) • ∑ j : Fin (M + 1), choiMatrix ((discardCopy j).comp T) := by
      ext ⟨i, u⟩ ⟨i', v⟩
      simp [choiMatrix, avgDiscard, Matrix.sum_apply]
    rw [IsCompletelyPositive, hchoi]
    have hnonneg : (0 : ℂ) ≤ (((M + 1 : ℕ) : ℂ)⁻¹) := by
      rw [show (((M + 1 : ℕ) : ℂ)⁻¹) = ((((M + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (Matrix.posSemidef_sum _ fun j _ =>
      (isQuantumChannel_discardCopy_comp j hT).1).smul hnonneg
  · intro X
    simp only [LinearMap.comp_apply, avgDiscard, LinearMap.smul_apply, LinearMap.sum_apply,
      Matrix.trace_smul, Matrix.trace_sum, smul_eq_mul]
    have htr (j : Fin (M + 1)) : (discardCopy j (T X)).trace = X.trace :=
      (isQuantumChannel_discardCopy_comp j hT).2 X
    simp_rw [htr, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hM1, one_mul]

/-- The $i$-th single-copy marginal after applying `avgDiscard` is the average of the
$(j.\text{succAbove } i)$-th marginals over all $j$. -/
@[category API, AMS 15 81]
theorem singleCopyMarginal_avgDiscard {d M : ℕ} (i : Fin M)
    (Y : Operator (Fin (M + 1) → Fin d)) :
    singleCopyMarginal i (avgDiscard Y) =
      (((M + 1 : ℕ) : ℂ)⁻¹) • ∑ j : Fin (M + 1), singleCopyMarginal (j.succAbove i) Y := by
  simp only [avgDiscard, LinearMap.smul_apply, LinearMap.sum_apply, map_smul, map_sum,
    singleCopyMarginal_discardCopy]

/-- The optimal cloning fidelity $F_{\mathrm{clon}}(N, M)$ is non-increasing in $M$ (for
$M \ge 1$). -/
@[category API, AMS 15 81 94]
theorem optimalCloningFidelity_antitone {d N M : ℕ} (hd : 1 ≤ d) (hM : 1 ≤ M)
    (μ : Measure (PureState d)) [IsProbabilityMeasure μ] :
    optimalCloningFidelity μ N (M + 1) ≤ optimalCloningFidelity μ N M := by
  have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hM1 : ((M + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero M)
  have hne : { f : ℝ | ∃ T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin (M + 1) → Fin d),
      IsQuantumChannel T ∧ avgCloningFidelity μ T = f }.Nonempty := by
    let e0 : Fin d := ⟨0, by omega⟩
    exact ⟨_, broadcastMeasureAndPrepare (M := M + 1)
      (fun _ : Fin 1 => (1 : Operator (Fin N → Fin d))) (fun _ => Matrix.single e0 e0 1),
      (isSymmetricCloner_broadcastMeasureAndPrepare
        ⟨fun _ => Matrix.PosSemidef.one, by simp⟩ (fun _ => isDensityMatrix_single_diag_one e0)).1,
      rfl⟩
  have hbdd : BddAbove { f : ℝ | ∃ T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d),
      IsQuantumChannel T ∧ avgCloningFidelity μ T = f } :=
    ⟨1, fun f ⟨T, hT, hf⟩ => hf ▸ (avgCloningFidelity_mem_Icc hM μ hT).2⟩
  refine csSup_le_csSup hbdd hne fun f ⟨T, hT, hf⟩ => ?_
  refine ⟨avgDiscard.comp T, isQuantumChannel_avgDiscard_comp hT, ?_⟩
  rw [← hf]
  simp only [avgCloningFidelity]
  congr 1 with ρ
  have hre (z : ℂ) : ((((M + 1 : ℕ) : ℂ)⁻¹) * z).re = (((M + 1 : ℕ) : ℝ)⁻¹) * z.re := by
    rw [show (((M + 1 : ℕ) : ℂ)⁻¹) = ((((M + 1 : ℕ) : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl,
      Complex.re_ofReal_mul]
  have hterm (i : Fin M) :
      pureFidelity ρ.1 (singleCopyMarginal i ((avgDiscard.comp T) (tensorPow ρ.1 N))) =
        (((M + 1 : ℕ) : ℝ)⁻¹) * ∑ j : Fin (M + 1),
          pureFidelity ρ.1 (singleCopyMarginal (j.succAbove i) (T (tensorPow ρ.1 N))) := by
    rw [LinearMap.comp_apply, singleCopyMarginal_avgDiscard, pureFidelity, Matrix.mul_smul,
      Matrix.trace_smul, smul_eq_mul, hre, Finset.mul_sum, Matrix.trace_sum, Complex.re_sum]
    rfl
  simp only [cloningFidelityAt, hterm]
  rw [← Finset.mul_sum, Finset.sum_comm]
  have hsum :
      ∑ j : Fin (M + 1), ∑ i : Fin M,
          pureFidelity ρ.1 (singleCopyMarginal (j.succAbove i) (T (tensorPow ρ.1 N))) =
        (M : ℝ) * ∑ k : Fin (M + 1),
          pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N))) := by
    have hstep (j : Fin (M + 1)) :
        ∑ i : Fin M,
            pureFidelity ρ.1 (singleCopyMarginal (j.succAbove i) (T (tensorPow ρ.1 N))) =
          (∑ k : Fin (M + 1),
            pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N)))) -
          pureFidelity ρ.1 (singleCopyMarginal j (T (tensorPow ρ.1 N))) := by
      have h := Fin.sum_univ_succAbove
        (fun k => pureFidelity ρ.1 (singleCopyMarginal k (T (tensorPow ρ.1 N)))) j
      linarith
    simp_rw [hstep, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul]
    push_cast
    ring
  rw [hsum]
  push_cast at hM1 ⊢
  field_simp

/-- Symmetrizing an $N \to M$ channel over all permutations of the $M$ output copies. -/
def symmetrizeChannel {d N M : ℕ}
    (T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)) :
    Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d) :=
  ((Nat.factorial M : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin M), (permuteCopies π).comp T

/-- Permuting the $M$ output copies of a quantum channel preserves being a quantum channel. -/
@[category API, AMS 15 81]
theorem isQuantumChannel_permuteCopies_comp {d N M : ℕ} (π : Equiv.Perm (Fin M))
    {T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)} (hT : IsQuantumChannel T) :
    IsQuantumChannel ((permuteCopies π).comp T) := by
  constructor
  · have hchoi : choiMatrix ((permuteCopies π).comp T) =
        (choiMatrix T).submatrix (fun p => (p.1, p.2 ∘ π)) (fun p => (p.1, p.2 ∘ π)) := by
      ext ⟨i, u⟩ ⟨i', v⟩
      rfl
    rw [IsCompletelyPositive, hchoi]
    exact hT.1.submatrix _
  · intro X
    simp only [LinearMap.comp_apply, Matrix.trace, Matrix.diag, permuteCopies_apply]
    let e : (Fin M → Fin d) ≃ (Fin M → Fin d) := Equiv.arrowCongr π (Equiv.refl (Fin d))
    calc
      ∑ u : Fin M → Fin d, T X (u ∘ π) (u ∘ π)
          = ∑ u : Fin M → Fin d, T X u u := Fintype.sum_equiv e.symm _ _ fun _ => rfl
      _ = (T X).trace := rfl
      _ = X.trace := hT.2 X

/-- Symmetrizing any $N \to M$ quantum channel produces a symmetric $N \to M$ cloning channel. -/
@[category API, AMS 15 81]
theorem isSymmetricCloner_symmetrizeChannel {d N M : ℕ}
    {T : Operator (Fin N → Fin d) →ₗ[ℂ] Operator (Fin M → Fin d)} (hT : IsQuantumChannel T) :
    IsSymmetricCloner (symmetrizeChannel T) := by
  have hfac : (Nat.factorial M : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero M)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · have hchoi : choiMatrix (symmetrizeChannel T) =
        ((Nat.factorial M : ℂ)⁻¹) • ∑ π : Equiv.Perm (Fin M),
          choiMatrix ((permuteCopies π).comp T) := by
      ext ⟨i, u⟩ ⟨i', v⟩
      simp [choiMatrix, symmetrizeChannel, Matrix.sum_apply]
    rw [IsCompletelyPositive, hchoi]
    have hnonneg : (0 : ℂ) ≤ ((Nat.factorial M : ℂ)⁻¹) := by
      rw [show ((Nat.factorial M : ℂ)⁻¹) = (((Nat.factorial M : ℝ)⁻¹ : ℝ) : ℂ) by push_cast; rfl]
      exact Complex.zero_le_real.mpr (by positivity)
    exact (Matrix.posSemidef_sum _ fun π _ => (isQuantumChannel_permuteCopies_comp π hT).1).smul
      hnonneg
  · intro X
    simp only [symmetrizeChannel, LinearMap.smul_apply, LinearMap.sum_apply, Matrix.trace_smul,
      Matrix.trace_sum, smul_eq_mul]
    have htr (π : Equiv.Perm (Fin M)) : (permuteCopies π (T X)).trace = X.trace :=
      (isQuantumChannel_permuteCopies_comp π hT).2 X
    simp_rw [LinearMap.comp_apply, htr, Finset.sum_const, Finset.card_univ, Fintype.card_perm,
      Fintype.card_fin, nsmul_eq_mul]
    rw [← mul_assoc, inv_mul_cancel₀ hfac, one_mul]
  · intro σ
    ext X u v
    simp only [LinearMap.comp_apply, permuteCopies_apply, symmetrizeChannel, LinearMap.smul_apply,
      LinearMap.sum_apply, Matrix.smul_apply, Matrix.sum_apply, smul_eq_mul]
    congr 1
    exact Fintype.sum_equiv (Equiv.mulLeft σ)
      (fun π : Equiv.Perm (Fin M) => T X ((u ∘ σ) ∘ π) ((v ∘ σ) ∘ π))
      (fun π : Equiv.Perm (Fin M) => T X (u ∘ π) (v ∘ π))
      fun _ => rfl

/-- The universal cloning fidelity formula $\frac{M(N + 1) + N(d - 1)}{M(N + d)}$ converges to
$\frac{N + 1}{N + d}$ as $M \to \infty$, consistent with the main theorem. -/
@[category test, AMS 15 81 94]
theorem universal_cloning_formula_tendsto (d N : ℕ) (hd : 1 ≤ d) :
    Filter.Tendsto
      (fun M : ℕ => ((M : ℝ) * (N + 1) + (N : ℝ) * ((d : ℝ) - 1)) / ((M : ℝ) * (N + d)))
      Filter.atTop (nhds (((N : ℝ) + 1) / ((N : ℝ) + d))) := by
  have hNd : (N : ℝ) + d ≠ 0 := by positivity
  have hev : ∀ᶠ M : ℕ in Filter.atTop,
      ((M : ℝ) * (N + 1) + (N : ℝ) * ((d : ℝ) - 1)) / ((M : ℝ) * (N + d)) =
        ((N : ℝ) + 1) / ((N : ℝ) + d) +
          ((N : ℝ) * ((d : ℝ) - 1) / ((N : ℝ) + d)) * ((M : ℝ)⁻¹) := by
    filter_upwards [Filter.eventually_ge_atTop 1] with M hM
    have hM0 : (M : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  refine Filter.Tendsto.congr' (hev.mono fun _ h => h.symm) ?_
  have h0 : Filter.Tendsto (fun M : ℕ => ((M : ℝ)⁻¹)) Filter.atTop (nhds 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  simpa using tendsto_const_nhds.add (tendsto_const_nhds.mul h0)

/-! ### Main theorem and variants -/

/--
**Open Quantum Problem 22: Asymptotic cloning is state estimation.**

For every finite dimension $d \ge 1$, every number $N$ of input copies, and every probability
measure $\mu$ on the pure states of $\mathbb{C}^d$, does the optimal average single-copy
$N \to M$ cloning fidelity $F_{\mathrm{clon}}(N, M)$ converge as $M \to \infty$ to the optimal
$N$-copy state-estimation fidelity $F_{\mathrm{est}}(N)$?

Yes. Proved by Bae and Acín [BA06] (and strengthened quantitatively by Chiribella and D'Ariano
[CD06]).
-/
@[category research solved, question, AMS 15 47 81 94]
theorem asymptotic_cloning_is_state_estimation :
    ∀ (d N : ℕ), 1 ≤ d →
      ∀ (μ : Measure (PureState d)) [IsProbabilityMeasure μ],
        Filter.Tendsto (fun M => optimalCloningFidelity μ N M) Filter.atTop
          (nhds (optimalEstimationFidelity μ N)) := by
  sorry

/--
Quantitative convergence rate of Chiribella and D'Ariano [CD06] (see also [Ch11]): for every
dimension $d \ge 1$, there exists a positive constant $c$ depending only on $d$ such that for all
$N$, all $M \ge 1$, and every probability measure $\mu$ on the pure states of $\mathbb{C}^d$,
$$|F_{\mathrm{clon}}(N, M) - F_{\mathrm{est}}(N)| \le \frac{c}{M}.$$
-/
@[category research solved, AMS 15 47 81 94]
theorem asymptotic_cloning_is_state_estimation.variants.convergence_rate :
    ∀ d : ℕ, 1 ≤ d → ∃ c : ℝ, 0 < c ∧
      ∀ (N M : ℕ), 1 ≤ M →
        ∀ (μ : Measure (PureState d)) [IsProbabilityMeasure μ],
          |optimalCloningFidelity μ N M - optimalEstimationFidelity μ N| ≤ c / (M : ℝ) := by
  sorry

/--
Keyl–Werner [KW99] and Bruß–Macchiavello [BM99]: for the unitarily invariant (Haar) probability
measure $\mu$ on the pure states of $\mathbb{C}^d$ ($d \ge 1$), the optimal $N$-copy
state-estimation fidelity is
$$F_{\mathrm{est}}(N) = \frac{N + 1}{N + d}.$$
-/
@[category research solved, AMS 15 47 81 94]
theorem asymptotic_cloning_is_state_estimation.variants.universal_estimation :
    ∀ (d N : ℕ), 1 ≤ d →
      ∀ (μ : Measure (PureState d)) [IsProbabilityMeasure μ], IsUnitaryInvariant μ →
        optimalEstimationFidelity μ N = ((N : ℝ) + 1) / ((N : ℝ) + d) := by
  sorry

/--
Werner [We98] and Keyl–Werner [KW99]: for the unitarily invariant (Haar) probability measure
$\mu$ on the pure states of $\mathbb{C}^d$ ($d \ge 1$) and $N \le M$ with $M \ge 1$, the optimal
average single-copy fidelity of $N \to M$ cloning is
$$F_{\mathrm{clon}}(N, M) = \frac{M(N + 1) + N(d - 1)}{M(N + d)}.$$
-/
@[category research solved, AMS 15 47 81 94]
theorem asymptotic_cloning_is_state_estimation.variants.universal_cloning :
    ∀ (d N M : ℕ), 1 ≤ d → 1 ≤ M → N ≤ M →
      ∀ (μ : Measure (PureState d)) [IsProbabilityMeasure μ], IsUnitaryInvariant μ →
        optimalCloningFidelity μ N M =
          ((M : ℝ) * (N + 1) + (N : ℝ) * ((d : ℝ) - 1)) / ((M : ℝ) * (N + d)) := by
  sorry

end

end OpenQuantumProblem22
