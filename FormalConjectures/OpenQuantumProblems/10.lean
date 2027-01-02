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
# Open Quantum Problem 10: Additivity of classical capacity and related problems

**Problem:** A finite-dimensional quantum channel is a completely positive, trace-preserving
linear map $\Phi : M_{d_{\mathrm{in}}}(\mathbb{C}) \to M_{d_{\mathrm{out}}}(\mathbb{C})$.
Two fundamental entropic quantities associated with $\Phi$ are:

1. The **minimum output entropy**
   $$S_{\min}(\Phi) = \inf_{\rho} S(\Phi(\rho)),$$
   where $\rho$ ranges over all input density matrices and
   $S(\sigma) = -\operatorname{Tr}(\sigma \log \sigma)$ is the von Neumann entropy.
2. The **Holevo capacity** (one-shot classical capacity)
   $$\chi(\Phi) = \sup_{\{p_i, \rho_i\}}
     \left[ S\!\left(\Phi\!\left(\sum_i p_i \rho_i\right)\right)
       - \sum_i p_i\, S(\Phi(\rho_i)) \right],$$
   where the supremum is over all finite ensembles of input density matrices $\rho_i$ with
   probabilities $p_i \ge 0$, $\sum_i p_i = 1$.

By the Holevo–Schumacher–Westmoreland theorem [Ho98, SW97], the classical capacity of $\Phi$ is
given by the regularization $C(\Phi) = \lim_{n \to \infty} \frac{1}{n} \chi(\Phi^{\otimes n})$.
For any two quantum channels $\Phi$ and $\Psi$, product inputs immediately yield subadditivity
of minimum output entropy,
$$S_{\min}(\Phi \otimes \Psi) \le S_{\min}(\Phi) + S_{\min}(\Psi),$$
and superadditivity of Holevo capacity,
$$\chi(\Phi) + \chi(\Psi) \le \chi(\Phi \otimes \Psi).$$
Open Quantum Problem 10 asks whether equality always holds (so that $C(\Phi) = \chi(\Phi)$
would be a single-letter formula).

**Resolution:** No. Shor [Sh04] proved that global additivity of the Holevo capacity, global
additivity of the minimum output entropy, global additivity of the entanglement of formation
(Open Quantum Problem 7), and strong superadditivity of the entanglement of formation are all
equivalent. Hastings [Ha09] subsequently constructed random unitary channels $\Phi$ for which
$S_{\min}(\Phi \otimes \bar{\Phi}) < S_{\min}(\Phi) + S_{\min}(\bar{\Phi})$, refuting the
additivity of minimum output entropy and, via Shor's equivalence, the additivity of the Holevo
capacity (see also [FKM10]).

Note: In this formalization we measure von Neumann entropy in nats (using the natural logarithm
`Real.log`). Changing the logarithm base multiplies $S$, $S_{\min}$, and $\chi$ by a positive
constant, so additivity, subadditivity, superadditivity, and vanishing are independent of the base.

*References:*
- Open Quantum Problems, Problem 10:
  <https://oqp.iqoqi.oeaw.ac.at/additivity-of-classical-capacity-and-related-problems>
- Formal Conjectures issue #3416:
  <https://github.com/google-deepmind/formal-conjectures/issues/3416>
- [Ho98] A. S. Holevo,
  *The Capacity of the Quantum Channel with General Signal States*,
  IEEE Trans. Inform. Theory 44(1), 269–273 (1998),
  [arXiv:quant-ph/9611023](https://arxiv.org/abs/quant-ph/9611023).
- [SW97] B. Schumacher and M. D. Westmoreland,
  *Sending classical information via noisy quantum channels*,
  Phys. Rev. A 56, 131–138 (1997).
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
- [FKM10] M. Fukuda, C. King and D. K. Moser,
  *Comments on Hastings' additivity counterexamples*,
  Commun. Math. Phys. 296, 111–143 (2010),
  [arXiv:0905.3697](https://arxiv.org/abs/0905.3697).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem10

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- A pure quantum state is a rank-one density matrix $\rho = |\psi\rangle\langle\psi|$. -/
def IsPureState {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  IsDensityMatrix ρ ∧ ∃ ψ : ι → ℂ, ρ = Matrix.vecMulVec ψ (star ψ)

/-- The Choi matrix of a linear map $\Phi : M_A(\mathbb{C}) \to M_B(\mathbb{C})$, whose
$(i, j)$ block is $\Phi(E_{ij})$. -/
def choiMatrix {A B : Type*} [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Matrix (A × B) (A × B) ℂ :=
  fun i j => Φ (Matrix.single i.1 j.1 1) i.2 j.2

/-- A quantum channel is a completely positive (via Choi's criterion) and trace-preserving
linear map between matrix algebras. -/
def IsQuantumChannel {A B : Type*} [Fintype A] [Fintype B] [DecidableEq A]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : Prop :=
  (choiMatrix Φ).PosSemidef ∧ ∀ X, (Φ X).trace = X.trace

/-- The tensor product $\Phi \otimes \Psi$ of two linear maps
$\Phi : M_{A_1}(\mathbb{C}) \to M_{B_1}(\mathbb{C})$ and
$\Psi : M_{A_2}(\mathbb{C}) \to M_{B_2}(\mathbb{C})$, uniquely characterized by
$(\Phi \otimes \Psi)(X \otimes Y) = \Phi(X) \otimes \Psi(Y)$. -/
def tensorChannel {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [DecidableEq A₁] [DecidableEq A₂]
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ) :
    Matrix (A₁ × A₂) (A₁ × A₂) ℂ →ₗ[ℂ] Matrix (B₁ × B₂) (B₁ × B₂) ℂ where
  toFun X := ∑ i₁ : A₁, ∑ j₁ : A₁, ∑ i₂ : A₂, ∑ j₂ : A₂,
    X (i₁, i₂) (j₁, j₂) • (Φ (Matrix.single i₁ j₁ 1) ⊗ₖ Ψ (Matrix.single i₂ j₂ 1))
  map_add' X Y := by
    simp only [Matrix.add_apply, add_smul, Finset.sum_add_distrib]
  map_smul' c X := by
    simp only [Matrix.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply]

/-- The von Neumann entropy $S(\sigma) = -\operatorname{Tr}(\sigma \log \sigma)$ (in nats),
defined via the continuous functional calculus for $x \mapsto -x \log x$. -/
noncomputable def vonNeumannEntropy {ι : Type*} [Fintype ι] [DecidableEq ι]
    (σ : Matrix ι ι ℂ) : ℝ :=
  (cfc Real.negMulLog σ).trace.re

/-- The minimum output entropy $S_{\min}(\Phi) = \inf_\rho S(\Phi(\rho))$ of a quantum channel
$\Phi$, where the infimum ranges over all input density matrices $\rho$. -/
noncomputable def minOutputEntropy {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sInf {x : ℝ | ∃ ρ : Matrix A A ℂ, IsDensityMatrix ρ ∧ x = vonNeumannEntropy (Φ ρ)}

/-- The Holevo capacity (one-shot classical capacity) $\chi(\Phi)$ of a quantum channel $\Phi$,
defined as the supremum of $S(\Phi(\sum_i p_i \rho_i)) - \sum_i p_i S(\Phi(\rho_i))$ over all
finite ensembles $\{p_i, \rho_i\}$ of input density matrices. -/
noncomputable def holevoCapacity {A B : Type*} [Fintype A] [Fintype B] [DecidableEq B]
    (Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ) : ℝ :=
  sSup {x : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Matrix A A ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (ρ i)) ∧
    x = vonNeumannEntropy (Φ (∑ i, (p i : ℂ) • ρ i)) -
      ∑ i, p i * vonNeumannEntropy (Φ (ρ i))}

/-- On Kronecker products, `tensorChannel Φ Ψ` acts factorwise as `Φ X ⊗ₖ Ψ Y`. -/
@[category test, AMS 15 81]
theorem tensorChannel_kronecker {A₁ B₁ A₂ B₂ : Type*} [Fintype A₁] [Fintype A₂]
    [DecidableEq A₁] [DecidableEq A₂]
    (Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ)
    (Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ)
    (X : Matrix A₁ A₁ ℂ) (Y : Matrix A₂ A₂ ℂ) :
    tensorChannel Φ Ψ (X ⊗ₖ Y) = Φ X ⊗ₖ Ψ Y := by
  have hX : X = ∑ i₁, ∑ j₁, X i₁ j₁ • Matrix.single i₁ j₁ (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single X
  have hY : Y = ∑ i₂, ∑ j₂, Y i₂ j₂ • Matrix.single i₂ j₂ (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single Y
  ext ⟨b₁, b₂⟩ ⟨b₁', b₂'⟩
  simp only [tensorChannel, LinearMap.coe_mk, AddHom.coe_mk, Matrix.sum_apply,
    Matrix.smul_apply, Matrix.kronecker_apply, smul_eq_mul]
  conv_rhs => rw [hX, hY]
  simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul]
  simp only [Finset.sum_mul]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i₁ _ => Finset.sum_congr rfl fun j₁ _ =>
    Finset.sum_congr rfl fun i₂ _ => Finset.sum_congr rfl fun j₂ _ => ?_
  ring

/-- The identity map on $M_A(\mathbb{C})$ is a quantum channel. -/
@[category test, AMS 15 47 81]
theorem IsQuantumChannel.id {A : Type*} [Fintype A] [DecidableEq A] :
    IsQuantumChannel (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) := by
  refine ⟨?_, fun _ => rfl⟩
  let v : A × A → ℂ := fun p => if p.1 = p.2 then 1 else 0
  have hchoi : choiMatrix (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) =
      Matrix.vecMulVec v (star v) := by
    ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
    by_cases h1 : i₁ = i₂ <;> by_cases h2 : j₁ = j₂ <;>
      simp [choiMatrix, Matrix.single, Matrix.vecMulVec_apply, v, h1, h2]
  rw [hchoi]
  exact Matrix.posSemidef_vecMulVec_self_star v

/-- Every quantum channel maps density matrices to density matrices. -/
@[category API, AMS 15 47 81]
theorem IsQuantumChannel.map_isDensityMatrix {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsQuantumChannel Φ) {ρ : Matrix A A ℂ} (hρ : IsDensityMatrix ρ) :
    IsDensityMatrix (Φ ρ) := by
  classical
  have hρ_sum : ρ = ∑ i, ∑ j, ρ i j • Matrix.single i j (1 : ℂ) := by
    simpa [Matrix.smul_single] using Matrix.matrix_eq_sum_single ρ
  have hΦ_entry : ∀ b₁ b₂, Φ ρ b₁ b₂ = ∑ i, ∑ j, ρ i j * choiMatrix Φ (i, b₁) (j, b₂) := by
    intro b₁ b₂
    conv_lhs => rw [hρ_sum]
    simp only [map_sum, map_smul, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, choiMatrix]
  refine ⟨Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨?_, ?_⟩, ?_⟩
  · ext b₁ b₂
    simp only [Matrix.conjTranspose_apply, hΦ_entry, star_sum, star_mul']
    calc
      ∑ i, ∑ j, star (ρ i j) * star (choiMatrix Φ (i, b₂) (j, b₁))
          = ∑ i, ∑ j, ρ j i * choiMatrix Φ (j, b₁) (i, b₂) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            have h1 : star (choiMatrix Φ (i, b₂) (j, b₁)) = choiMatrix Φ (j, b₁) (i, b₂) :=
              hΦ.1.isHermitian.apply (j, b₁) (i, b₂)
            have h2 : star (ρ i j) = ρ j i := hρ.1.isHermitian.apply j i
            rw [h1, h2]
      _ = ∑ j, ∑ i, ρ j i * choiMatrix Φ (j, b₁) (i, b₂) := Finset.sum_comm
  · intro v
    open scoped MatrixOrder in
    obtain ⟨K, hK⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hρ.1.nonneg
    have hρK : ∀ i j, ρ i j = ∑ k : A, star (K k i) * K k j := by
      intro i j
      have := congrArg (fun M : Matrix A A ℂ => M i j) hK
      simpa [Matrix.mul_apply, Matrix.conjTranspose_apply] using this
    let w : A → A × B → ℂ := fun k p => K k p.1 * v p.2
    have hquad : star v ⬝ᵥ (Φ ρ).mulVec v =
        ∑ k : A, star (w k) ⬝ᵥ (choiMatrix Φ).mulVec (w k) := by
      simp only [dotProduct, Matrix.mulVec, Pi.star_apply, hΦ_entry, hρK, w,
        Fintype.sum_prod_type, star_mul', Finset.mul_sum, Finset.sum_mul]
      calc
        ∑ b₁, ∑ b₂, ∑ i, ∑ j, ∑ k, star (v b₁) * (star (K k i) * K k j *
            choiMatrix Φ (i, b₁) (j, b₂) * v b₂)
            = ∑ b₁, ∑ b₂, ∑ i, ∑ k, ∑ j, star (v b₁) * (star (K k i) * K k j *
                choiMatrix Φ (i, b₁) (j, b₂) * v b₂) := by
              refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
                Finset.sum_congr rfl fun i _ => Finset.sum_comm
        _ = ∑ b₁, ∑ b₂, ∑ k, ∑ i, ∑ j, star (v b₁) * (star (K k i) * K k j *
                choiMatrix Φ (i, b₁) (j, b₂) * v b₂) := by
              refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun b₂ _ =>
                Finset.sum_comm
        _ = ∑ b₁, ∑ k, ∑ b₂, ∑ i, ∑ j, star (v b₁) * (star (K k i) * K k j *
                choiMatrix Φ (i, b₁) (j, b₂) * v b₂) := by
              refine Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        _ = ∑ k, ∑ b₁, ∑ b₂, ∑ i, ∑ j, star (v b₁) * (star (K k i) * K k j *
                choiMatrix Φ (i, b₁) (j, b₂) * v b₂) := Finset.sum_comm
        _ = ∑ k, ∑ b₁, ∑ i, ∑ b₂, ∑ j, star (v b₁) * (star (K k i) * K k j *
                choiMatrix Φ (i, b₁) (j, b₂) * v b₂) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun b₁ _ =>
                Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ b₁, ∑ b₂, ∑ j, star (v b₁) * (star (K k i) * K k j *
                choiMatrix Φ (i, b₁) (j, b₂) * v b₂) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ b₁, ∑ j, ∑ b₂, star (v b₁) * (star (K k i) * K k j *
                choiMatrix Φ (i, b₁) (j, b₂) * v b₂) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun b₁ _ => Finset.sum_comm
        _ = ∑ k, ∑ i, ∑ b₁, ∑ j, ∑ b₂, star (K k i) * star (v b₁) *
              (choiMatrix Φ (i, b₁) (j, b₂) * (K k j * v b₂)) := by
              refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ =>
                Finset.sum_congr rfl fun b₁ _ => Finset.sum_congr rfl fun j _ =>
                  Finset.sum_congr rfl fun b₂ _ => by ring
    rw [hquad]
    exact Finset.sum_nonneg fun k _ =>
      (Matrix.posSemidef_iff_dotProduct_mulVec.mp hΦ.1).2 (w k)
  · rw [hΦ.2 ρ, hρ.2]

/-- The tensor product of two quantum channels is a quantum channel. -/
@[category API, AMS 15 47 81]
theorem IsQuantumChannel.tensorChannel {A₁ B₁ A₂ B₂ : Type*}
    [Fintype A₁] [Fintype B₁] [Fintype A₂] [Fintype B₂] [DecidableEq A₁] [DecidableEq A₂]
    {Φ : Matrix A₁ A₁ ℂ →ₗ[ℂ] Matrix B₁ B₁ ℂ} {Ψ : Matrix A₂ A₂ ℂ →ₗ[ℂ] Matrix B₂ B₂ ℂ}
    (hΦ : IsQuantumChannel Φ) (hΨ : IsQuantumChannel Ψ) :
    IsQuantumChannel (OpenQuantumProblem10.tensorChannel Φ Ψ) := by
  constructor
  · let e : (A₁ × A₂) × (B₁ × B₂) → (A₁ × B₁) × (A₂ × B₂) :=
      fun p => ((p.1.1, p.2.1), (p.1.2, p.2.2))
    have hchoi : choiMatrix (OpenQuantumProblem10.tensorChannel Φ Ψ) =
        (choiMatrix Φ ⊗ₖ choiMatrix Ψ).submatrix e e := by
      ext ⟨⟨a₁, a₂⟩, ⟨b₁, b₂⟩⟩ ⟨⟨a₁', a₂'⟩, ⟨b₁', b₂'⟩⟩
      have hsingle : Matrix.single (a₁, a₂) (a₁', a₂') (1 : ℂ) =
          Matrix.single a₁ a₁' (1 : ℂ) ⊗ₖ Matrix.single a₂ a₂' (1 : ℂ) := by
        ext ⟨x₁, x₂⟩ ⟨y₁, y₂⟩
        by_cases h1 : a₁ = x₁ <;> by_cases h2 : a₂ = x₂ <;>
          by_cases h3 : a₁' = y₁ <;> by_cases h4 : a₂' = y₂ <;>
          simp [Matrix.single, h1, h2, h3, h4]
      simp only [choiMatrix, hsingle, tensorChannel_kronecker, Matrix.kronecker_apply,
        Matrix.submatrix_apply, e]
    rw [hchoi]
    exact (hΦ.1.kronecker hΨ.1).submatrix e
  · intro X
    have htr₁ : ∀ a b : A₁, (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp [Matrix.trace_single_eq_same]
      · simp only [hab, ↓reduceIte, Matrix.trace, Matrix.diag]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases ha : a = i
        · subst ha
          simp [Matrix.single, Ne.symm hab]
        · simp [Matrix.single, ha]
    have htr₂ : ∀ a b : A₂, (Matrix.single a b (1 : ℂ)).trace = if a = b then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab
        simp [Matrix.trace_single_eq_same]
      · simp only [hab, ↓reduceIte, Matrix.trace, Matrix.diag]
        refine Finset.sum_eq_zero fun i _ => ?_
        by_cases ha : a = i
        · subst ha
          simp [Matrix.single, Ne.symm hab]
        · simp [Matrix.single, ha]
    change (∑ i₁, ∑ j₁, ∑ i₂, ∑ j₂,
      X (i₁, i₂) (j₁, j₂) • (Φ (Matrix.single i₁ j₁ 1) ⊗ₖ Ψ (Matrix.single i₂ j₂ 1))).trace =
      X.trace
    simp only [Matrix.trace_sum, Matrix.trace_smul, Matrix.trace_kronecker, hΦ.2, hΨ.2,
      htr₁, htr₂, smul_eq_mul, mul_ite, mul_one, mul_zero,
      Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type]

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

/-- The von Neumann entropy of a density matrix on a $d$-dimensional space is bounded above by
$d e^{-1}$. -/
@[category API, AMS 15 47 81 94]
theorem vonNeumannEntropy_le_card_mul_exp_neg_one {ι : Type*} [Fintype ι] [DecidableEq ι]
    {σ : Matrix ι ι ℂ} (hσ : IsDensityMatrix σ) :
    vonNeumannEntropy σ ≤ (Fintype.card ι : ℝ) * Real.exp (-1) := by
  rw [vonNeumannEntropy_eq_sum_eigenvalues hσ.1.isHermitian]
  calc
    ∑ i : ι, Real.negMulLog (hσ.1.isHermitian.eigenvalues i)
        ≤ ∑ _i : ι, Real.exp (-1) := by
          refine Finset.sum_le_sum fun i _ => ?_
          set x := hσ.1.isHermitian.eigenvalues i
          have hx : 0 ≤ x := hσ.1.eigenvalues_nonneg i
          rcases hx.eq_or_lt with h0 | hxpos
          · rw [← h0, Real.negMulLog_zero]
            exact le_of_lt (Real.exp_pos _)
          · have hlog := Real.log_le_sub_one_of_pos (div_pos (Real.exp_pos (-1)) hxpos)
            rw [Real.log_div (Real.exp_ne_zero _) (ne_of_gt hxpos), Real.log_exp] at hlog
            have hle : -Real.log x ≤ Real.exp (-1) / x := by linarith
            have hmul := mul_le_mul_of_nonneg_left hle hx
            rw [mul_div_cancel₀ _ (ne_of_gt hxpos)] at hmul
            simpa [Real.negMulLog, neg_mul] using hmul
    _ = (Fintype.card ι : ℝ) * Real.exp (-1) := by simp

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

/-- The minimum output entropy of any quantum channel is nonnegative. -/
@[category API, AMS 15 47 81 94]
theorem minOutputEntropy_nonneg {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ}
    (hΦ : IsQuantumChannel Φ) :
    0 ≤ minOutputEntropy Φ := by
  apply Real.sInf_nonneg
  rintro x ⟨ρ, hρ, rfl⟩
  exact vonNeumannEntropy_nonneg (hΦ.map_isDensityMatrix hρ)

/-- The identity channel on any nonempty finite-dimensional space has minimum output entropy `0`. -/
@[category test, AMS 15 47 81 94]
theorem minOutputEntropy_id {A : Type*} [Fintype A] [DecidableEq A] [Nonempty A] :
    minOutputEntropy (LinearMap.id : Matrix A A ℂ →ₗ[ℂ] Matrix A A ℂ) = 0 := by
  refine le_antisymm ?_ (minOutputEntropy_nonneg IsQuantumChannel.id)
  obtain ⟨u⟩ := ‹Nonempty A›
  have hvec : Matrix.single u u (1 : ℂ) =
      Matrix.vecMulVec (Pi.single u (1 : ℂ)) (star (Pi.single u (1 : ℂ))) := by
    ext i j
    by_cases hi : i = u <;> by_cases hj : j = u <;>
      simp [Matrix.single, Matrix.vecMulVec_apply, hi, hj, Ne.symm]
  have hdm : IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
    refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
    rw [hvec]
    exact Matrix.posSemidef_vecMulVec_self_star _
  refine csInf_le ⟨0, ?_⟩ ⟨Matrix.single u u (1 : ℂ), hdm, ?_⟩
  · rintro x ⟨ρ, hρ, rfl⟩
    exact vonNeumannEntropy_nonneg hρ
  · exact (vonNeumannEntropy_single u).symm

/-- The Holevo capacity of any quantum channel on a nonempty input space is nonnegative. -/
@[category API, AMS 15 47 81 94]
theorem holevoCapacity_nonneg {A B : Type*} [Fintype A] [Fintype B]
    [DecidableEq A] [DecidableEq B] [Nonempty A]
    {Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ} (hΦ : IsQuantumChannel Φ) :
    0 ≤ holevoCapacity Φ := by
  obtain ⟨u⟩ := ‹Nonempty A›
  have hvec : Matrix.single u u (1 : ℂ) =
      Matrix.vecMulVec (Pi.single u (1 : ℂ)) (star (Pi.single u (1 : ℂ))) := by
    ext i j
    by_cases hi : i = u <;> by_cases hj : j = u <;>
      simp [Matrix.single, Matrix.vecMulVec_apply, hi, hj, Ne.symm]
  have hdm : IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
    refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
    rw [hvec]
    exact Matrix.posSemidef_vecMulVec_self_star _
  refine le_csSup ⟨(Fintype.card B : ℝ) * Real.exp (-1), ?_⟩ ?_
  · rintro x ⟨k, p, ρ, hp, hsum, hρ, rfl⟩
    have havg : IsDensityMatrix (∑ i, (p i : ℂ) • ρ i) := by
      refine ⟨Matrix.posSemidef_sum _ fun i _ =>
          (hρ i).1.smul (Complex.zero_le_real.mpr (hp i)), ?_⟩
      simpa [Matrix.trace_sum, Matrix.trace_smul, (hρ _).2] using congrArg Complex.ofReal hsum
    have hle := vonNeumannEntropy_le_card_mul_exp_neg_one (hΦ.map_isDensityMatrix havg)
    have hsub : 0 ≤ ∑ i, p i * vonNeumannEntropy (Φ (ρ i)) :=
      Finset.sum_nonneg fun i _ =>
        mul_nonneg (hp i) (vonNeumannEntropy_nonneg (hΦ.map_isDensityMatrix (hρ i)))
    linarith
  · refine ⟨1, fun _ => 1, fun _ => Matrix.single u u (1 : ℂ), fun _ => zero_le_one, by simp,
      fun _ => hdm, ?_⟩
    simp

/-- A constant state-preparation map $X \mapsto (\operatorname{Tr} X)\,\sigma$ is a quantum
channel with minimum output entropy $S(\sigma)$ and Holevo capacity `0`. -/
@[category test, AMS 15 47 81 94]
theorem statePreparation_minOutputEntropy_and_holevoCapacity {A B : Type*}
    [Fintype A] [Fintype B] [DecidableEq A] [DecidableEq B] [Nonempty A]
    {σ : Matrix B B ℂ} (hσ : IsDensityMatrix σ) :
    let Φ : Matrix A A ℂ →ₗ[ℂ] Matrix B B ℂ :=
      { toFun := fun X => X.trace • σ
        map_add' := fun X Y => by simp [Matrix.trace_add, add_smul]
        map_smul' := fun c X => by simp [Matrix.trace_smul, mul_smul] }
    IsQuantumChannel Φ ∧ minOutputEntropy Φ = vonNeumannEntropy σ ∧ holevoCapacity Φ = 0 := by
  intro Φ
  obtain ⟨u⟩ := ‹Nonempty A›
  have hvec : Matrix.single u u (1 : ℂ) =
      Matrix.vecMulVec (Pi.single u (1 : ℂ)) (star (Pi.single u (1 : ℂ))) := by
    ext i j
    by_cases hi : i = u <;> by_cases hj : j = u <;>
      simp [Matrix.single, Matrix.vecMulVec_apply, hi, hj, Ne.symm]
  have hdm : IsDensityMatrix (Matrix.single u u (1 : ℂ)) := by
    refine ⟨?_, Matrix.trace_single_eq_same _ _⟩
    rw [hvec]
    exact Matrix.posSemidef_vecMulVec_self_star _
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have hchoi : choiMatrix Φ = (1 : Matrix A A ℂ) ⊗ₖ σ := by
      ext ⟨i₁, i₂⟩ ⟨j₁, j₂⟩
      by_cases hij : i₁ = j₁
      · subst hij
        simp [choiMatrix, Φ, Matrix.trace_single_eq_same]
      · have htr0 : (Matrix.single i₁ j₁ (1 : ℂ)).trace = 0 := by
          simp only [Matrix.trace, Matrix.diag]
          refine Finset.sum_eq_zero fun i _ => ?_
          by_cases hi : i₁ = i
          · subst hi
            simp [Matrix.single, Ne.symm hij]
          · simp [Matrix.single, hi]
        simp [choiMatrix, Φ, htr0, hij]
    rw [hchoi]
    exact Matrix.PosSemidef.one.kronecker hσ.1
  · intro X
    simp [Φ, Matrix.trace_smul, hσ.2]
  · have hset : {x : ℝ | ∃ ρ : Matrix A A ℂ, IsDensityMatrix ρ ∧ x = vonNeumannEntropy (Φ ρ)} =
        {vonNeumannEntropy σ} := by
      ext x
      constructor
      · rintro ⟨ρ, hρ, rfl⟩
        simp [Φ, hρ.2]
      · rintro rfl
        exact ⟨Matrix.single u u (1 : ℂ), hdm, by simp [Φ, hdm.2]⟩
    rw [minOutputEntropy, hset, csInf_singleton]
  · have hset : {x : ℝ | ∃ (k : ℕ) (p : Fin k → ℝ) (ρ : Fin k → Matrix A A ℂ),
        (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (ρ i)) ∧
        x = vonNeumannEntropy (Φ (∑ i, (p i : ℂ) • ρ i)) -
          ∑ i, p i * vonNeumannEntropy (Φ (ρ i))} = {0} := by
      ext x
      constructor
      · rintro ⟨k, p, ρ, -, hsum, hρ, rfl⟩
        have htr : (∑ i, (p i : ℂ) • ρ i).trace = 1 := by
          simpa [Matrix.trace_sum, Matrix.trace_smul, (hρ _).2] using congrArg Complex.ofReal hsum
        have hsum_ent : ∑ i, p i * vonNeumannEntropy (Φ (ρ i)) = vonNeumannEntropy σ := by
          simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, (hρ _).2, one_smul, ← Finset.sum_mul,
            hsum, one_mul]
        have hPhi_avg : Φ (∑ i, (p i : ℂ) • ρ i) = σ := by
          change (∑ i, (p i : ℂ) • ρ i).trace • σ = σ
          rw [htr, one_smul]
        rw [hPhi_avg, hsum_ent, sub_self]
        rfl
      · rintro rfl
        refine ⟨1, fun _ => 1, fun _ => Matrix.single u u (1 : ℂ), fun _ => zero_le_one, by simp,
          fun _ => hdm, ?_⟩
        simp
    rw [holevoCapacity, hset, csSup_singleton]

/--
**Open Quantum Problem 10 (Additivity of Holevo capacity).** Is the Holevo capacity
(one-shot classical capacity) additive under tensor products, i.e. does
$\chi(\Phi \otimes \Psi) = \chi(\Phi) + \chi(\Psi)$ hold for all finite-dimensional quantum
channels $\Phi$ and $\Psi$?

No. By Shor's equivalence theorem [Sh04] together with Hastings' counterexample to the additivity
of minimum output entropy [Ha09], additivity of the Holevo capacity fails in general; hence
entangled inputs can strictly enhance classical communication capacity across quantum channels.
-/
@[category research solved, question, AMS 15 47 81 94]
theorem additivity_of_holevo_capacity :
    ¬ ∀ (dIn₁ dOut₁ dIn₂ dOut₂ : ℕ),
      0 < dIn₁ → 0 < dOut₁ → 0 < dIn₂ → 0 < dOut₂ →
      ∀ (Φ : Matrix (Fin dIn₁) (Fin dIn₁) ℂ →ₗ[ℂ] Matrix (Fin dOut₁) (Fin dOut₁) ℂ)
        (Ψ : Matrix (Fin dIn₂) (Fin dIn₂) ℂ →ₗ[ℂ] Matrix (Fin dOut₂) (Fin dOut₂) ℂ),
        IsQuantumChannel Φ → IsQuantumChannel Ψ →
        holevoCapacity (tensorChannel Φ Ψ) = holevoCapacity Φ + holevoCapacity Ψ := by
  sorry

/--
**Open Quantum Problem 10 (Additivity of minimum output entropy).** Is the minimum output
entropy additive under tensor products, i.e. does
$S_{\min}(\Phi \otimes \Psi) = S_{\min}(\Phi) + S_{\min}(\Psi)$ hold for all finite-dimensional
quantum channels $\Phi$ and $\Psi$?

No. Hastings [Ha09] showed that for sufficiently large dimensions there exist random unitary
channels $\Phi$ whose tensor product with their complex conjugate $\bar{\Phi}$ strictly violates
additivity: $S_{\min}(\Phi \otimes \bar{\Phi}) < S_{\min}(\Phi) + S_{\min}(\bar{\Phi})$.
-/
@[category research solved, question, AMS 15 47 81 94]
theorem additivity_of_min_output_entropy :
    ¬ ∀ (dIn₁ dOut₁ dIn₂ dOut₂ : ℕ),
      0 < dIn₁ → 0 < dOut₁ → 0 < dIn₂ → 0 < dOut₂ →
      ∀ (Φ : Matrix (Fin dIn₁) (Fin dIn₁) ℂ →ₗ[ℂ] Matrix (Fin dOut₁) (Fin dOut₁) ℂ)
        (Ψ : Matrix (Fin dIn₂) (Fin dIn₂) ℂ →ₗ[ℂ] Matrix (Fin dOut₂) (Fin dOut₂) ℂ),
        IsQuantumChannel Φ → IsQuantumChannel Ψ →
        minOutputEntropy (tensorChannel Φ Ψ) = minOutputEntropy Φ + minOutputEntropy Ψ := by
  sorry

/--
**Shor's Equivalence Theorem [Sh04].** Global additivity of the Holevo capacity over all
finite-dimensional quantum channels is equivalent to global additivity of the minimum output
entropy over all finite-dimensional quantum channels.
-/
@[category research solved, AMS 15 47 81 94]
theorem additivity_of_holevo_capacity.variants.shor_equivalence :
    (∀ (dIn₁ dOut₁ dIn₂ dOut₂ : ℕ),
      0 < dIn₁ → 0 < dOut₁ → 0 < dIn₂ → 0 < dOut₂ →
      ∀ (Φ : Matrix (Fin dIn₁) (Fin dIn₁) ℂ →ₗ[ℂ] Matrix (Fin dOut₁) (Fin dOut₁) ℂ)
        (Ψ : Matrix (Fin dIn₂) (Fin dIn₂) ℂ →ₗ[ℂ] Matrix (Fin dOut₂) (Fin dOut₂) ℂ),
        IsQuantumChannel Φ → IsQuantumChannel Ψ →
        holevoCapacity (tensorChannel Φ Ψ) = holevoCapacity Φ + holevoCapacity Ψ) ↔
    (∀ (dIn₁ dOut₁ dIn₂ dOut₂ : ℕ),
      0 < dIn₁ → 0 < dOut₁ → 0 < dIn₂ → 0 < dOut₂ →
      ∀ (Φ : Matrix (Fin dIn₁) (Fin dIn₁) ℂ →ₗ[ℂ] Matrix (Fin dOut₁) (Fin dOut₁) ℂ)
        (Ψ : Matrix (Fin dIn₂) (Fin dIn₂) ℂ →ₗ[ℂ] Matrix (Fin dOut₂) (Fin dOut₂) ℂ),
        IsQuantumChannel Φ → IsQuantumChannel Ψ →
        minOutputEntropy (tensorChannel Φ Ψ) = minOutputEntropy Φ + minOutputEntropy Ψ) := by
  sorry

/--
Subadditivity of the minimum output entropy: for all quantum channels $\Phi$ and $\Psi$,
$S_{\min}(\Phi \otimes \Psi) \le S_{\min}(\Phi) + S_{\min}(\Psi)$. This follows from restricting
to product input states $\rho_1 \otimes \rho_2$ and using additivity of von Neumann entropy on
product states.
-/
@[category textbook, AMS 15 47 81 94]
theorem additivity_of_min_output_entropy.variants.subadditivity :
    ∀ (dIn₁ dOut₁ dIn₂ dOut₂ : ℕ),
      0 < dIn₁ → 0 < dOut₁ → 0 < dIn₂ → 0 < dOut₂ →
      ∀ (Φ : Matrix (Fin dIn₁) (Fin dIn₁) ℂ →ₗ[ℂ] Matrix (Fin dOut₁) (Fin dOut₁) ℂ)
        (Ψ : Matrix (Fin dIn₂) (Fin dIn₂) ℂ →ₗ[ℂ] Matrix (Fin dOut₂) (Fin dOut₂) ℂ),
        IsQuantumChannel Φ → IsQuantumChannel Ψ →
        minOutputEntropy (tensorChannel Φ Ψ) ≤ minOutputEntropy Φ + minOutputEntropy Ψ := by
  sorry

/--
Superadditivity of the Holevo capacity: for all quantum channels $\Phi$ and $\Psi$,
$\chi(\Phi) + \chi(\Psi) \le \chi(\Phi \otimes \Psi)$. This follows from taking product
ensembles $\{p_i q_j, \rho_i \otimes \sigma_j\}$ and using additivity of von Neumann entropy
on product states.
-/
@[category textbook, AMS 15 47 81 94]
theorem additivity_of_holevo_capacity.variants.superadditivity :
    ∀ (dIn₁ dOut₁ dIn₂ dOut₂ : ℕ),
      0 < dIn₁ → 0 < dOut₁ → 0 < dIn₂ → 0 < dOut₂ →
      ∀ (Φ : Matrix (Fin dIn₁) (Fin dIn₁) ℂ →ₗ[ℂ] Matrix (Fin dOut₁) (Fin dOut₁) ℂ)
        (Ψ : Matrix (Fin dIn₂) (Fin dIn₂) ℂ →ₗ[ℂ] Matrix (Fin dOut₂) (Fin dOut₂) ℂ),
        IsQuantumChannel Φ → IsQuantumChannel Ψ →
        holevoCapacity Φ + holevoCapacity Ψ ≤ holevoCapacity (tensorChannel Φ Ψ) := by
  sorry

end OpenQuantumProblem10
