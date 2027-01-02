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
# Open Quantum Problem 7: Additivity of entanglement of formation

**Problem:** The entanglement of formation $E_F(\rho)$ of a bipartite density matrix $\rho$ on
$\mathcal{H}_A \otimes \mathcal{H}_B$ is defined by the convex-roof formula
$$E_F(\rho) = \inf \left\{ \sum_i p_i\, S(\operatorname{Tr}_B \sigma_i) \;\middle|\;
  \rho = \sum_i p_i \sigma_i \right\},$$
where $p_i \ge 0$, $\sum_i p_i = 1$, each $\sigma_i$ is a pure state, and
$S(\sigma) = -\operatorname{Tr}(\sigma \log \sigma)$ is the von Neumann entropy [BDSW96].
(By concavity of $S$, the infimum over pure-state decompositions agrees with the infimum over
arbitrary convex decompositions into density matrices.)

Given bipartite states $\rho_1$ on $\mathcal{H}_{A_1} \otimes \mathcal{H}_{B_1}$ and $\rho_2$ on
$\mathcal{H}_{A_2} \otimes \mathcal{H}_{B_2}$, their tensor product $\rho_1 \otimes \rho_2$
regrouped across the bipartition $(A_1 A_2) \mid (B_1 B_2)$ always satisfies subadditivity:
$$E_F(\rho_1 \otimes \rho_2) \le E_F(\rho_1) + E_F(\rho_2).$$
Open Quantum Problem 7 asks whether equality always holds.

**Resolution:** No. Shor [Sh04] proved that global additivity of the entanglement of formation is
equivalent to the additivity of the minimum output entropy and the Holevo capacity of quantum
channels (Open Quantum Problem 10). Hastings [Ha09] subsequently constructed a counterexample to
the additivity of minimum output entropy, thereby refuting the additivity of entanglement of
formation in general.

Note: In this formalization we measure von Neumann entropy in nats (using the natural logarithm
`Real.log`). Changing the logarithm base multiplies $S$ and $E_F$ by a positive constant, so
additivity, subadditivity, and vanishing on separable states are independent of the base.

*References:*
- Open Quantum Problems, Problem 7:
  <https://oqp.iqoqi.oeaw.ac.at/additivity-of-entanglement-of-formation>
- Formal Conjectures issue #3413:
  <https://github.com/google-deepmind/formal-conjectures/issues/3413>
- [BDSW96] C. H. Bennett, D. P. DiVincenzo, J. A. Smolin and W. K. Wootters,
  *Mixed-state entanglement and quantum error correction*, Phys. Rev. A 54, 3824–3851 (1996),
  [arXiv:quant-ph/9604024](https://arxiv.org/abs/quant-ph/9604024).
- [VDC02] G. Vidal, W. Dür and J. I. Cirac,
  *Entanglement cost of mixed states*, Phys. Rev. Lett. 89, 027901 (2002),
  [arXiv:quant-ph/0112131](https://arxiv.org/abs/quant-ph/0112131).
- [Sh04] P. W. Shor,
  *Equivalence of additivity questions in quantum information theory*,
  Commun. Math. Phys. 246, 453–472 (2004),
  [arXiv:quant-ph/0305035](https://arxiv.org/abs/quant-ph/0305035).
- [KW05] O. Krüger and R. F. Werner,
  *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166).
- [Ha09] M. B. Hastings,
  *Superadditivity of communication capacity using entangled inputs*,
  Nature Physics 5, 255–257 (2009),
  [arXiv:0809.3972](https://arxiv.org/abs/0809.3972).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem7

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A pure quantum state is a rank-one density matrix $\rho = |\psi\rangle\langle\psi|$. -/
def IsPureState {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  IsDensityMatrix ρ ∧ ∃ ψ : ι → ℂ, ρ = Matrix.vecMulVec ψ (star ψ)

/-- A bipartite state on $A \otimes B$ is separable if it is a finite convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of product density matrices. -/
def IsSeparable {A B : Type*} [Fintype A] [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) : Prop :=
  ∃ (k : ℕ) (p : Fin k → ℝ) (α : Fin k → Matrix A A ℂ) (β : Fin k → Matrix B B ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, (p i : ℂ) • (α i ⊗ₖ β i)

/-- The partial trace $\operatorname{Tr}_B(\rho)$ over the second subsystem $B$. -/
def partialTraceRight {A B : Type*} [Fintype B] (ρ : Matrix (A × B) (A × B) ℂ) :
    Matrix A A ℂ :=
  fun i j => ∑ b : B, ρ (i, b) (j, b)

/-- The von Neumann entropy $S(\sigma) = -\operatorname{Tr}(\sigma \log \sigma)$ (in nats),
defined via the continuous functional calculus for $x \mapsto -x \log x$. -/
noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.negMulLog σ).trace.re

/-- The tensor product $\rho_1 \otimes \rho_2$ of two bipartite operators $\rho_1$ on
$A_1 \otimes B_1$ and $\rho_2$ on $A_2 \otimes B_2$, regrouped onto
$(A_1 \otimes A_2) \otimes (B_1 \otimes B_2)$. -/
def bipartiteTensor {A₁ B₁ A₂ B₂ : Type*}
    (ρ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (ρ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    Matrix ((A₁ × A₂) × (B₁ × B₂)) ((A₁ × A₂) × (B₁ × B₂)) ℂ :=
  let e : (A₁ × A₂) × (B₁ × B₂) → (A₁ × B₁) × (A₂ × B₂) :=
    fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
  (ρ₁ ⊗ₖ ρ₂).submatrix e e

/-- The entanglement of formation $E_F(\rho)$ of a bipartite state $\rho$ on $A \otimes B$,
defined as the infimum of $\sum_i p_i\, S(\operatorname{Tr}_B \sigma_i)$ over all finite
convex decompositions $\rho = \sum_i p_i \sigma_i$ into pure states $\sigma_i$. -/
noncomputable def entanglementOfFormation {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] (ρ : Matrix (A × B) (A × B) ℂ) : ℝ :=
  sInf {x : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (σ : Fin k → Matrix (A × B) (A × B) ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsPureState (σ i)) ∧
    ρ = ∑ i, (p i : ℂ) • σ i ∧
    x = ∑ i, p i * vonNeumannEntropy (partialTraceRight (σ i))}

/-- Tracing out the second factor of a Kronecker product yields $(\operatorname{Tr} Y)\, X$. -/
@[category test, AMS 15 81]
theorem partialTraceRight_kronecker {A B : Type*} [Fintype B]
    (X : Matrix A A ℂ) (Y : Matrix B B ℂ) :
    partialTraceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [partialTraceRight, Matrix.trace, Matrix.diag, Finset.mul_sum, mul_comm]

/-- Partial trace over $B_1 \otimes B_2$ commutes with the regrouped bipartite tensor product. -/
@[category test, AMS 15 81]
theorem partialTraceRight_bipartiteTensor {A₁ B₁ A₂ B₂ : Type*} [Fintype B₁] [Fintype B₂]
    (ρ₁ : Matrix (A₁ × B₁) (A₁ × B₁) ℂ) (ρ₂ : Matrix (A₂ × B₂) (A₂ × B₂) ℂ) :
    partialTraceRight (bipartiteTensor ρ₁ ρ₂) =
      partialTraceRight ρ₁ ⊗ₖ partialTraceRight ρ₂ := by
  ext ⟨a₁, a₂⟩ ⟨a₁', a₂'⟩
  simp [partialTraceRight, bipartiteTensor, Fintype.sum_prod_type, Finset.sum_mul_sum]

/-- The partial trace of a bipartite density matrix is a density matrix. -/
@[category API, AMS 15 81]
theorem IsDensityMatrix.partialTraceRight {A B : Type*} [Fintype A] [Fintype B]
    {ρ : Matrix (A × B) (A × B) ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (partialTraceRight ρ) := by
  classical
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, OpenQuantumProblem7.partialTraceRight, star_sum]
    exact Finset.sum_congr rfl fun b _ => hρ.1.isHermitian.apply (i, b) (j, b)
  · intro v
    have hsum : star v ⬝ᵥ (OpenQuantumProblem7.partialTraceRight ρ).mulVec v =
        ∑ b : B, star (fun p : A × B => if p.2 = b then v p.1 else 0) ⬝ᵥ
          ρ.mulVec (fun p : A × B => if p.2 = b then v p.1 else 0) := by
      have hterm (b : B) :
          star (fun p : A × B => if p.2 = b then v p.1 else 0) ⬝ᵥ
            ρ.mulVec (fun p : A × B => if p.2 = b then v p.1 else 0) =
          ∑ a₁ : A, ∑ a₂ : A, star (v a₁) * (ρ (a₁, b) (a₂, b) * v a₂) := by
        simp only [dotProduct, Matrix.mulVec, Fintype.sum_prod_type, Pi.star_apply,
          apply_ite star, star_zero, ite_mul, zero_mul, mul_ite, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Finset.mul_sum]
        refine Finset.sum_congr rfl fun a₁ _ => ?_
        rw [Finset.sum_comm]
        simp
      simp_rw [hterm]
      simp only [dotProduct, Matrix.mulVec, OpenQuantumProblem7.partialTraceRight,
        Pi.star_apply, Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ a₁ : A, ∑ a₂ : A, ∑ b : B, star (v a₁) * (ρ (a₁, b) (a₂, b) * v a₂)
            = ∑ a₁ : A, ∑ b : B, ∑ a₂ : A, star (v a₁) * (ρ (a₁, b) (a₂, b) * v a₂) := by
              refine Finset.sum_congr rfl fun a₁ _ => ?_
              rw [Finset.sum_comm]
        _ = ∑ b : B, ∑ a₁ : A, ∑ a₂ : A, star (v a₁) * (ρ (a₁, b) (a₂, b) * v a₂) :=
              Finset.sum_comm
    rw [hsum]
    exact Finset.sum_nonneg fun b _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hρ.1).2 _
  · simpa [Matrix.trace, Matrix.diag, OpenQuantumProblem7.partialTraceRight,
      Fintype.sum_prod_type] using hρ.2

/-- The Kronecker product of two pure states is a pure state. -/
@[category API, AMS 15 81]
theorem IsPureState.kronecker {A B : Type*} [Fintype A] [Fintype B]
    {σ₁ : Matrix A A ℂ} {σ₂ : Matrix B B ℂ} (h₁ : IsPureState σ₁) (h₂ : IsPureState σ₂) :
    IsPureState (σ₁ ⊗ₖ σ₂) := by
  obtain ⟨⟨h₁p, h₁t⟩, ψ, rfl⟩ := h₁
  obtain ⟨⟨h₂p, h₂t⟩, φ, rfl⟩ := h₂
  refine ⟨⟨h₁p.kronecker h₂p, by rw [Matrix.trace_kronecker, h₁t, h₂t, mul_one]⟩,
    fun p => ψ p.1 * φ p.2, ?_⟩
  ext ⟨a₁, b₁⟩ ⟨a₂, b₂⟩
  simp [Matrix.vecMulVec_apply]
  ring

/-- The von Neumann entropy of a Hermitian matrix equals $\sum_i (- \lambda_i \log \lambda_i)$,
where $\lambda_i$ are its eigenvalues. -/
@[category API, AMS 15 47 81 94]
theorem vonNeumannEntropy_eq_sum_eigenvalues {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : σ.IsHermitian) :
    vonNeumannEntropy σ = ∑ i, Real.negMulLog (hσ.eigenvalues i) := by
  rw [vonNeumannEntropy, hσ.cfc_eq Real.negMulLog, Matrix.IsHermitian.cfc,
    Unitary.conjStarAlgAut_apply, Matrix.trace_mul_cycle, Unitary.coe_star_mul_self, one_mul,
    Matrix.trace_diagonal]
  simp [Complex.re_sum]

/-- The von Neumann entropy of a density matrix is nonnegative. -/
@[category API, AMS 15 47 81 94]
theorem vonNeumannEntropy_nonneg {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    0 ≤ vonNeumannEntropy σ := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues hσ.1.isHermitian]
  have hsum : ∑ i, hσ.1.isHermitian.eigenvalues i = 1 := by
    have ht := hσ.2.symm.trans hσ.1.isHermitian.trace_eq_sum_eigenvalues
    simpa [Complex.re_sum] using congrArg Complex.re ht.symm
  refine Finset.sum_nonneg fun i _ => Real.negMulLog_nonneg (hσ.1.eigenvalues_nonneg i) ?_
  rw [← hsum]
  exact Finset.single_le_sum (fun j _ => hσ.1.eigenvalues_nonneg j) (Finset.mem_univ i)

/-- Every pure state has zero von Neumann entropy. -/
@[category API, AMS 15 47 81 94]
theorem vonNeumannEntropy_eq_zero_of_isPureState {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : IsPureState σ) :
    vonNeumannEntropy σ = 0 := by
  obtain ⟨⟨hpos, htr⟩, ψ, rfl⟩ := hσ
  have hidem : Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec ψ (star ψ) =
      Matrix.vecMulVec ψ (star ψ) := by
    ext i j
    have hnorm : ∑ k, star (ψ k) * ψ k = 1 := by
      simpa [Matrix.trace, Matrix.diag, Matrix.vecMulVec_apply, mul_comm] using htr
    calc
      (Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec ψ (star ψ)) i j
          = ∑ k, ψ i * star (ψ k) * (ψ k * star (ψ j)) := by
            simp [Matrix.mul_apply, Matrix.vecMulVec_apply]
      _ = ψ i * (∑ k, star (ψ k) * ψ k) * star (ψ j) := by
            simp only [Finset.mul_sum, Finset.sum_mul, mul_assoc]
      _ = Matrix.vecMulVec ψ (star ψ) i j := by
            rw [hnorm, mul_one, Matrix.vecMulVec_apply, Pi.star_apply]
  rw [vonNeumannEntropy_eq_sum_eigenvalues hpos.isHermitian]
  refine Finset.sum_eq_zero fun i _ => ?_
  set μ := hpos.isHermitian.eigenvalues i
  set v : ι → ℂ := (hpos.isHermitian.eigenvectorBasis i).ofLp
  have hv_ne : v ≠ 0 :=
    (WithLp.ofLp_eq_zero 2).ne.2 (hpos.isHermitian.eigenvectorBasis.orthonormal.ne_zero i)
  have heig : Matrix.vecMulVec ψ (star ψ) *ᵥ v = (μ : ℂ) • v := by
    simpa [v, μ] using hpos.isHermitian.mulVec_eigenvectorBasis i
  have hsq : ((μ : ℂ) * (μ : ℂ)) • v = (μ : ℂ) • v := by
    calc
      ((μ : ℂ) * (μ : ℂ)) • v = (μ : ℂ) • ((μ : ℂ) • v) := by rw [mul_smul]
      _ = Matrix.vecMulVec ψ (star ψ) *ᵥ (Matrix.vecMulVec ψ (star ψ) *ᵥ v) := by
            rw [heig, Matrix.mulVec_smul, ← heig]
      _ = (Matrix.vecMulVec ψ (star ψ) * Matrix.vecMulVec ψ (star ψ)) *ᵥ v := by
            rw [Matrix.mulVec_mulVec]
      _ = (μ : ℂ) • v := by rw [hidem, heig]
  have hsub : ((μ * μ - μ : ℝ) : ℂ) • v = 0 := by
    rw [Complex.ofReal_sub, Complex.ofReal_mul, sub_smul, hsq, sub_self]
  have hzero : μ * μ - μ = 0 := by
    rcases smul_eq_zero.mp hsub with h | h
    · exact Complex.ofReal_eq_zero.mp h
    · exact absurd h hv_ne
  rcases mul_eq_zero.mp (show μ * (μ - 1) = 0 by linarith) with h | h
  · simp [h]
  · simp [sub_eq_zero.mp h]

/-- A pure computational-basis projector has von Neumann entropy `0`. -/
@[category test, AMS 15 47 81 94]
theorem vonNeumannEntropy_single {ι : Type*} [Fintype ι] [DecidableEq ι] (u : ι) :
    vonNeumannEntropy (Matrix.single u u (1 : ℂ)) = 0 := by
  apply vonNeumannEntropy_eq_zero_of_isPureState
  have hvec : Matrix.single u u (1 : ℂ) =
      Matrix.vecMulVec (Pi.single u (1 : ℂ)) (star (Pi.single u (1 : ℂ))) := by
    ext i j
    by_cases hi : i = u <;> by_cases hj : j = u <;>
      simp [Matrix.single, Matrix.vecMulVec_apply, hi, hj, Ne.symm]
  refine ⟨⟨?_, Matrix.trace_single_eq_same _ _⟩, Pi.single u (1 : ℂ), hvec⟩
  rw [hvec]
  exact Matrix.posSemidef_vecMulVec_self_star _

/-- The maximally mixed $2 \times 2$ state $\tfrac{1}{2} I_2$ has von Neumann entropy $\log 2$. -/
@[category test, AMS 15 47 81 94]
theorem vonNeumannEntropy_maximallyMixed_two :
    vonNeumannEntropy (((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) = Real.log 2 := by
  have halg : (((2 : ℝ)⁻¹ : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)) =
      algebraMap ℝ (Matrix (Fin 2) (Fin 2) ℂ) (2 : ℝ)⁻¹ := by
    ext i j
    by_cases h : i = j <;> simp [Algebra.algebraMap_eq_smul_one, Complex.real_smul, h]
  rw [vonNeumannEntropy, halg, cfc_algebraMap, Algebra.algebraMap_eq_smul_one,
    Matrix.trace_smul, Matrix.trace_one]
  simp only [Fintype.card_fin, Nat.cast_ofNat, Complex.real_smul, Real.negMulLog, Real.log_inv,
    neg_mul, mul_neg, neg_neg, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    Complex.re_ofNat, Complex.im_ofNat, zero_mul, sub_zero]
  ring

/-- The entanglement of formation is always nonnegative. -/
@[category API, AMS 15 47 81 94]
theorem entanglementOfFormation_nonneg {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (ρ : Matrix (A × B) (A × B) ℂ) :
    0 ≤ entanglementOfFormation ρ := by
  apply Real.sInf_nonneg
  rintro x ⟨k, p, σ, hp, -, hσ, -, rfl⟩
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (hp i) (vonNeumannEntropy_nonneg (hσ i).1.partialTraceRight)

/-- A product of pure states has zero entanglement of formation. -/
@[category test, AMS 15 47 81 94]
theorem entanglementOfFormation_kronecker_pure {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] {σ₁ : Matrix A A ℂ} {σ₂ : Matrix B B ℂ}
    (h₁ : IsPureState σ₁) (h₂ : IsPureState σ₂) :
    entanglementOfFormation (σ₁ ⊗ₖ σ₂) = 0 := by
  refine le_antisymm ?_ (entanglementOfFormation_nonneg _)
  refine csInf_le ⟨0, ?_⟩ ?_
  · rintro x ⟨k, p, σ, hp, -, hσ, -, rfl⟩
    exact Finset.sum_nonneg fun i _ =>
      mul_nonneg (hp i) (vonNeumannEntropy_nonneg (hσ i).1.partialTraceRight)
  · refine ⟨1, fun _ => 1, fun _ => σ₁ ⊗ₖ σ₂, fun _ => zero_le_one, by simp,
      fun _ => h₁.kronecker h₂, by simp, ?_⟩
    simp [partialTraceRight_kronecker, h₂.1.2, vonNeumannEntropy_eq_zero_of_isPureState h₁]

/--
**Open Quantum Problem 7.** Is the entanglement of formation additive under tensor products,
i.e. does $E_F(\rho_1 \otimes \rho_2) = E_F(\rho_1) + E_F(\rho_2)$ hold for all bipartite
density matrices $\rho_1$ and $\rho_2$?

No. By Shor's equivalence theorem [Sh04] together with Hastings' counterexample to the additivity
of minimum output entropy of quantum channels [Ha09], additivity of entanglement of formation
fails in general.
-/
@[category research solved, question, AMS 15 47 81 94]
theorem additivity_of_entanglement_of_formation :
    ¬ ∀ (dA₁ dB₁ dA₂ dB₂ : ℕ)
      (ρ₁ : Matrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ)
      (ρ₂ : Matrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ),
      IsDensityMatrix ρ₁ → IsDensityMatrix ρ₂ →
      entanglementOfFormation (bipartiteTensor ρ₁ ρ₂) =
        entanglementOfFormation ρ₁ + entanglementOfFormation ρ₂ := by
  sorry

/--
Subadditivity of the entanglement of formation: for all bipartite density matrices $\rho_1$ and
$\rho_2$, $E_F(\rho_1 \otimes \rho_2) \le E_F(\rho_1) + E_F(\rho_2)$. This follows by taking the
tensor product of near-optimal pure-state decompositions and using additivity of von Neumann
entropy on product states.
-/
@[category textbook, AMS 15 47 81 94]
theorem additivity_of_entanglement_of_formation.variants.subadditivity :
    ∀ (dA₁ dB₁ dA₂ dB₂ : ℕ)
      (ρ₁ : Matrix (Fin dA₁ × Fin dB₁) (Fin dA₁ × Fin dB₁) ℂ)
      (ρ₂ : Matrix (Fin dA₂ × Fin dB₂) (Fin dA₂ × Fin dB₂) ℂ),
      IsDensityMatrix ρ₁ → IsDensityMatrix ρ₂ →
      entanglementOfFormation (bipartiteTensor ρ₁ ρ₂) ≤
        entanglementOfFormation ρ₁ + entanglementOfFormation ρ₂ := by
  sorry

/--
The entanglement of formation vanishes on every separable bipartite state [BDSW96].
-/
@[category textbook, AMS 15 47 81 94]
theorem additivity_of_entanglement_of_formation.variants.separable_eq_zero :
    ∀ (dA dB : ℕ) (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsSeparable ρ → entanglementOfFormation ρ = 0 := by
  sorry

end OpenQuantumProblem7
