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
# Open Quantum Problem 3: Polynomial entanglement invariants

**Problem:** Two bipartite quantum states $\rho$ and $\sigma$ on
$\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ are *equally entangled*, or *locally unitarily
equivalent* (LU-equivalent), if there exist unitaries $U_A \in U(d_A)$ and $U_B \in U(d_B)$ such
that $\rho = (U_A \otimes U_B) \sigma (U_A \otimes U_B)^*$. A *polynomial entanglement invariant*
is a polynomial in the matrix entries of $\rho$ that is constant on local-unitary orbits. Are the
polynomial entanglement invariants *complete*, i.e., do they separate local-unitary equivalence
classes of density matrices?

This problem is **solved affirmatively**. As recorded on the Open Quantum Problems page, the
completeness follows from a theorem of Onishchik and Vinberg [OV90, Chap. 3, §4, Theorem 3]: the
orbits of a compact linear group acting on a finite-dimensional real vector space are separated by
polynomial invariants. Applying this to the compact group $U(d_A) \times U(d_B)$ acting by
conjugation on the real vector space of Hermitian matrices on
$\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ yields completeness for bipartite states
(`polynomial_entanglement_invariants`), and the same argument for $\prod_{r=1}^k U(d_r)$ yields
completeness for multipartite states (`polynomial_entanglement_invariants.variants.multipartite`).
By Hilbert's finiteness theorem for compact linear groups, a finite set of polynomial invariants
already suffices in any fixed local dimensions
(`polynomial_entanglement_invariants.variants.finite_set` and
`polynomial_entanglement_invariants.variants.multipartite_finite_set`).

We formulate `IsLUInvariantPoly` as invariance on all complex matrices. Since the real subspace of
Hermitian matrices is Zariski-dense in the space of all complex matrices, invariance on all complex
matrices is equivalent to invariance on all Hermitian matrices. Moreover, as proved in
`forall_real_isLUInvariantPoly_iff`, restricting to polynomials that take real values on Hermitian
matrices has the same separating power on Hermitian (and hence density) matrices.

Bases for the ring of polynomial local-unitary invariants were described by Grassl, Rötteler and
Beth [GRB98] and Rains [Ra00]. Explicit small generating sets were studied in low dimensions,
notably by Makhlin [Ma02] for two-qubit mixed states and by Sudbery [Su01] for three-qubit pure
states.

*References:*
- Open Quantum Problems, Problem 3:
  <https://oqp.iqoqi.oeaw.ac.at/polynomial-entanglement-invariants>
- Formal Conjectures issue #3403:
  <https://github.com/google-deepmind/formal-conjectures/issues/3403>
- [OV90] A. L. Onishchik and E. B. Vinberg, *Lie Groups and Algebraic Groups*,
  Springer, Berlin (1990), Chap. 3, §4, Theorem 3.
- [GRB98] M. Grassl, M. Rötteler and T. Beth, *Computing local invariants of qubit systems*,
  Phys. Rev. A 58, 1833–1839 (1998),
  [arXiv:quant-ph/9712040](https://arxiv.org/abs/quant-ph/9712040).
- [Ra00] E. M. Rains, *Polynomial invariants of quantum codes*,
  IEEE Trans. Inf. Theory 46, 54–59 (2000),
  [arXiv:quant-ph/9704042](https://arxiv.org/abs/quant-ph/9704042).
- [Ma02] Y. Makhlin, *Nonlocal properties of two-qubit gates and mixed states, and the optimization
  of quantum computations*, Quantum Inf. Process. 1, 243–252 (2002),
  [arXiv:quant-ph/0002045](https://arxiv.org/abs/quant-ph/0002045).
- [Su01] A. Sudbery, *On local invariants of pure three-qubit states*,
  J. Phys. A 34, 643–652 (2001), [arXiv:quant-ph/0001116](https://arxiv.org/abs/quant-ph/0001116).
- [KW05] O. Krüger and R. F. Werner, *Some open problems in quantum information theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem3

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Two bipartite matrices $\rho$ and $\sigma$ on $\mathbb{C}^n \otimes \mathbb{C}^m$ are
locally unitarily equivalent (LU-equivalent) if there exist unitaries $U_A \in U(n)$ and
$U_B \in U(m)$ such that $\rho = (U_A \otimes U_B) \sigma (U_A \otimes U_B)^*$. -/
def LUEquiv {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (ρ σ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ U_A ∈ Matrix.unitaryGroup n ℂ, ∃ U_B ∈ Matrix.unitaryGroup m ℂ,
    ρ = (U_A ⊗ₖ U_B) * σ * star (U_A ⊗ₖ U_B)

/-- Evaluate a multivariate complex polynomial in the matrix entry variables $X_{i,j}$ at a
matrix $A$. -/
noncomputable def evalMatrix {ι : Type*} (P : MvPolynomial (ι × ι) ℂ) (A : Matrix ι ι ℂ) : ℂ :=
  MvPolynomial.eval (fun idx => A idx.1 idx.2) P

/-- A complex polynomial $P$ in the entries of a bipartite matrix is a local-unitary (LU) invariant
polynomial if $P((U_A \otimes U_B) A (U_A \otimes U_B)^*) = P(A)$ for all local unitaries
$U_A \in U(n)$, $U_B \in U(m)$ and all matrices $A$. -/
def IsLUInvariantPoly {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (P : MvPolynomial ((n × m) × (n × m)) ℂ) : Prop :=
  ∀ U_A ∈ Matrix.unitaryGroup n ℂ, ∀ U_B ∈ Matrix.unitaryGroup m ℂ,
    ∀ A : Matrix (n × m) (n × m) ℂ,
      evalMatrix P ((U_A ⊗ₖ U_B) * A * star (U_A ⊗ₖ U_B)) = evalMatrix P A

section BipartiteAPI

variable {n m : Type*} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]

/-- The Kronecker product of two unitary matrices is unitary. -/
@[category API, AMS 15 20 81]
theorem kronecker_mem_unitaryGroup {U_A : Matrix n n ℂ} {U_B : Matrix m m ℂ}
    (hA : U_A ∈ Matrix.unitaryGroup n ℂ) (hB : U_B ∈ Matrix.unitaryGroup m ℂ) :
    U_A ⊗ₖ U_B ∈ Matrix.unitaryGroup (n × m) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff] at hA hB ⊢
  rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker,
    ← Matrix.mul_kronecker_mul, ← Matrix.star_eq_conjTranspose, ← Matrix.star_eq_conjTranspose,
    hA, hB, Matrix.one_kronecker_one]

/-- Local-unitary equivalence is reflexive. -/
@[category API, AMS 15 20 81]
theorem LUEquiv.refl (ρ : Matrix (n × m) (n × m) ℂ) : LUEquiv ρ ρ :=
  ⟨1, one_mem _, 1, one_mem _, by simp⟩

/-- Local-unitary equivalence is symmetric. -/
@[category API, AMS 15 20 81]
theorem LUEquiv.symm {ρ σ : Matrix (n × m) (n × m) ℂ} (h : LUEquiv ρ σ) : LUEquiv σ ρ := by
  obtain ⟨U_A, hA, U_B, hB, rfl⟩ := h
  have hA' : star U_A ∈ Matrix.unitaryGroup n ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa using Matrix.mem_unitaryGroup_iff'.mp hA)
  have hB' : star U_B ∈ Matrix.unitaryGroup m ℂ :=
    Matrix.mem_unitaryGroup_iff.mpr (by simpa using Matrix.mem_unitaryGroup_iff'.mp hB)
  refine ⟨star U_A, hA', star U_B, hB', ?_⟩
  have hU : U_A ⊗ₖ U_B ∈ Matrix.unitaryGroup (n × m) ℂ := kronecker_mem_unitaryGroup hA hB
  have hstar : star U_A ⊗ₖ star U_B = star (U_A ⊗ₖ U_B) := by
    simp [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_kronecker]
  rw [hstar, star_star]
  calc
    σ = 1 * σ * 1 := by simp
    _ = (star (U_A ⊗ₖ U_B) * (U_A ⊗ₖ U_B)) * σ * (star (U_A ⊗ₖ U_B) * (U_A ⊗ₖ U_B)) := by
      rw [Matrix.mem_unitaryGroup_iff'.mp hU]
    _ = star (U_A ⊗ₖ U_B) * ((U_A ⊗ₖ U_B) * σ * star (U_A ⊗ₖ U_B)) * (U_A ⊗ₖ U_B) := by
      simp [Matrix.mul_assoc]

/-- Local-unitary equivalence is transitive. -/
@[category API, AMS 15 20 81]
theorem LUEquiv.trans {ρ σ τ : Matrix (n × m) (n × m) ℂ} (h₁ : LUEquiv ρ σ) (h₂ : LUEquiv σ τ) :
    LUEquiv ρ τ := by
  obtain ⟨U_A, hUA, U_B, hUB, rfl⟩ := h₁
  obtain ⟨V_A, hVA, V_B, hVB, rfl⟩ := h₂
  refine ⟨U_A * V_A, mul_mem hUA hVA, U_B * V_B, mul_mem hUB hVB, ?_⟩
  rw [Matrix.mul_kronecker_mul, star_mul]
  simp [Matrix.mul_assoc]

/-- Local-unitary equivalence preserves the property of being a density matrix. -/
@[category API, AMS 15 81]
theorem LUEquiv.isDensityMatrix {ρ σ : Matrix (n × m) (n × m) ℂ} (h : LUEquiv ρ σ)
    (hσ : IsDensityMatrix σ) : IsDensityMatrix ρ := by
  obtain ⟨U_A, hA, U_B, hB, rfl⟩ := h
  have hU := kronecker_mem_unitaryGroup hA hB
  refine ⟨?_, ?_⟩
  · simpa [Matrix.star_eq_conjTranspose] using hσ.1.mul_mul_conjTranspose_same (U_A ⊗ₖ U_B)
  · rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hU, one_mul, hσ.2]

/-- Locally unitarily equivalent matrices take the same value on every LU-invariant polynomial. -/
@[category API, AMS 13 15 81]
theorem LUEquiv.evalMatrix_eq {ρ σ : Matrix (n × m) (n × m) ℂ} (h : LUEquiv ρ σ)
    {P : MvPolynomial ((n × m) × (n × m)) ℂ} (hP : IsLUInvariantPoly P) :
    evalMatrix P ρ = evalMatrix P σ := by
  obtain ⟨U_A, hA, U_B, hB, rfl⟩ := h
  exact hP U_A hA U_B hB σ

/-- The trace polynomial $\sum_i X_{i,i}$. -/
noncomputable def tracePoly {ι : Type*} [Fintype ι] : MvPolynomial (ι × ι) ℂ :=
  ∑ i : ι, MvPolynomial.X (i, i)

/-- Evaluating `tracePoly` at a matrix $A$ gives $\operatorname{Tr}(A)$. -/
@[category test, AMS 13 15]
theorem evalMatrix_tracePoly {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    evalMatrix tracePoly A = A.trace := by
  simp [evalMatrix, tracePoly, Matrix.trace]

/-- The trace polynomial is an LU-invariant polynomial. -/
@[category test, AMS 13 15 81]
theorem isLUInvariantPoly_tracePoly :
    IsLUInvariantPoly (tracePoly (ι := n × m)) := by
  intro U_A hA U_B hB A
  have hU := kronecker_mem_unitaryGroup hA hB
  rw [evalMatrix_tracePoly, evalMatrix_tracePoly, Matrix.trace_mul_cycle,
    Matrix.mem_unitaryGroup_iff'.mp hU, one_mul]

/-- The purity polynomial $\sum_{i,j} X_{i,j} X_{j,i}$, evaluating to $\operatorname{Tr}(A^2)$. -/
noncomputable def purityPoly {ι : Type*} [Fintype ι] : MvPolynomial (ι × ι) ℂ :=
  ∑ i : ι, ∑ j : ι, MvPolynomial.X (i, j) * MvPolynomial.X (j, i)

/-- Evaluating `purityPoly` at a matrix $A$ gives $\operatorname{Tr}(A^2)$. -/
@[category test, AMS 13 15]
theorem evalMatrix_purityPoly {ι : Type*} [Fintype ι] (A : Matrix ι ι ℂ) :
    evalMatrix purityPoly A = (A * A).trace := by
  simp [evalMatrix, purityPoly, Matrix.trace, Matrix.mul_apply]

/-- The purity polynomial $\operatorname{Tr}(A^2)$ is an LU-invariant polynomial. -/
@[category test, AMS 13 15 81]
theorem isLUInvariantPoly_purityPoly :
    IsLUInvariantPoly (purityPoly (ι := n × m)) := by
  intro U_A hA U_B hB A
  have hU := kronecker_mem_unitaryGroup hA hB
  rw [evalMatrix_purityPoly, evalMatrix_purityPoly]
  calc
    ((U_A ⊗ₖ U_B) * A * star (U_A ⊗ₖ U_B) * ((U_A ⊗ₖ U_B) * A * star (U_A ⊗ₖ U_B))).trace
      = ((U_A ⊗ₖ U_B) * (A * (star (U_A ⊗ₖ U_B) * (U_A ⊗ₖ U_B)) * A) *
          star (U_A ⊗ₖ U_B)).trace := by
          simp [Matrix.mul_assoc]
    _ = ((U_A ⊗ₖ U_B) * (A * A) * star (U_A ⊗ₖ U_B)).trace := by
          rw [Matrix.mem_unitaryGroup_iff'.mp hU, mul_one]
    _ = (A * A).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hU, one_mul]

/-- The partial trace $\operatorname{Tr}_B(A)$ over the second subsystem. -/
def partialTraceB (A : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  Matrix.of fun a₁ a₂ => ∑ b : m, A (a₁, b) (a₂, b)

omit [DecidableEq n] in
/-- Local-unitary conjugation acts on $\operatorname{Tr}_B(A)$ by conjugation with $U_A$. -/
@[category API, AMS 15 81]
theorem partialTraceB_conj_kronecker {U_A : Matrix n n ℂ} {U_B : Matrix m m ℂ}
    (hB : U_B ∈ Matrix.unitaryGroup m ℂ) (A : Matrix (n × m) (n × m) ℂ) :
    partialTraceB ((U_A ⊗ₖ U_B) * A * star (U_A ⊗ₖ U_B)) =
      U_A * partialTraceB A * star U_A := by
  have hB' : star U_B * U_B = 1 := Matrix.mem_unitaryGroup_iff'.mp hB
  ext a₁ a₂
  simp only [partialTraceB, Matrix.of_apply, Matrix.mul_apply, Matrix.kronecker_apply,
    Matrix.star_apply, Fintype.sum_prod_type]
  have hstep : ∀ x₁ x₂ : n, ∀ y₁ y₂ : m,
      (∑ b : m, U_A a₁ x₁ * U_B b y₁ * A (x₁, y₁) (x₂, y₂) * star (U_A a₂ x₂ * U_B b y₂)) =
        U_A a₁ x₁ * A (x₁, y₁) (x₂, y₂) * star (U_A a₂ x₂) * (star U_B * U_B) y₂ y₁ := by
    intro x₁ x₂ y₁ y₂
    rw [Matrix.mul_apply]
    simp_rw [Matrix.star_apply, star_mul', Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    ring
  calc
    ∑ b : m, ∑ x₂ : n, ∑ y₂ : m,
        (∑ x₁ : n, ∑ y₁ : m, U_A a₁ x₁ * U_B b y₁ * A (x₁, y₁) (x₂, y₂)) *
          star (U_A a₂ x₂ * U_B b y₂)
      = ∑ x₂ : n, ∑ y₂ : m, ∑ x₁ : n, ∑ y₁ : m,
          ∑ b : m, U_A a₁ x₁ * U_B b y₁ * A (x₁, y₁) (x₂, y₂) *
            star (U_A a₂ x₂ * U_B b y₂) := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun y₂ _ => ?_
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun x₁ _ => ?_
          rw [Finset.sum_comm]
    _ = ∑ x₂ : n, ∑ y₂ : m, ∑ x₁ : n, ∑ y₁ : m,
          U_A a₁ x₁ * A (x₁, y₁) (x₂, y₂) * star (U_A a₂ x₂) * (1 : Matrix m m ℂ) y₂ y₁ := by
          simp_rw [hstep, hB']
    _ = ∑ x₂ : n, (∑ x₁ : n, U_A a₁ x₁ * ∑ y₁ : m, A (x₁, y₁) (x₂, y₁)) * star (U_A a₂ x₂) := by
          refine Finset.sum_congr rfl fun x₂ _ => ?_
          simp only [Matrix.one_apply, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
            Finset.mem_univ, ↓reduceIte, Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]

/-- The reduced-state purity polynomial $\operatorname{Tr}((\operatorname{Tr}_B A)^2)$, a
genuinely bipartite LU invariant that is not invariant under general global unitaries. -/
noncomputable def reducedPurityPolyA : MvPolynomial ((n × m) × (n × m)) ℂ :=
  ∑ a₁ : n, ∑ a₂ : n,
    (∑ b₁ : m, MvPolynomial.X ((a₁, b₁), (a₂, b₁))) *
      (∑ b₂ : m, MvPolynomial.X ((a₂, b₂), (a₁, b₂)))

omit [DecidableEq n] [DecidableEq m] in
/-- Evaluating `reducedPurityPolyA` at $A$ gives $\operatorname{Tr}((\operatorname{Tr}_B A)^2)$. -/
@[category test, AMS 13 15 81]
theorem evalMatrix_reducedPurityPolyA (A : Matrix (n × m) (n × m) ℂ) :
    evalMatrix reducedPurityPolyA A = (partialTraceB A * partialTraceB A).trace := by
  simp [evalMatrix, reducedPurityPolyA, partialTraceB, Matrix.trace, Matrix.mul_apply]

/-- The reduced-state purity $\operatorname{Tr}((\operatorname{Tr}_B A)^2)$ is an LU-invariant
polynomial. -/
@[category test, AMS 13 15 81]
theorem isLUInvariantPoly_reducedPurityPolyA :
    IsLUInvariantPoly (reducedPurityPolyA (n := n) (m := m)) := by
  intro U_A hA U_B hB A
  rw [evalMatrix_reducedPurityPolyA, evalMatrix_reducedPurityPolyA,
    partialTraceB_conj_kronecker hB]
  calc
    (U_A * partialTraceB A * star U_A * (U_A * partialTraceB A * star U_A)).trace
      = (U_A * (partialTraceB A * (star U_A * U_A) * partialTraceB A) * star U_A).trace := by
          simp [Matrix.mul_assoc]
    _ = (U_A * (partialTraceB A * partialTraceB A) * star U_A).trace := by
          rw [Matrix.mem_unitaryGroup_iff'.mp hA, mul_one]
    _ = (partialTraceB A * partialTraceB A).trace := by
          rw [Matrix.trace_mul_cycle, Matrix.mem_unitaryGroup_iff'.mp hA, one_mul]

/-- The conjugate-transpose polynomial $P^\dagger$, obtained by conjugating every coefficient of
$P$ and swapping the variable $X_{i,j}$ with $X_{j,i}$. -/
noncomputable def conjTransposePoly {ι : Type*} (P : MvPolynomial (ι × ι) ℂ) :
    MvPolynomial (ι × ι) ℂ :=
  MvPolynomial.eval₂ (MvPolynomial.C.comp (starRingEnd ℂ))
    (fun idx => MvPolynomial.X (idx.2, idx.1)) P

/-- Evaluating $P^\dagger$ at $A$ equals $\overline{P(A^*)}$. -/
@[category API, AMS 13 15]
theorem evalMatrix_conjTransposePoly {ι : Type*} (P : MvPolynomial (ι × ι) ℂ)
    (A : Matrix ι ι ℂ) :
    evalMatrix (conjTransposePoly P) A = star (evalMatrix P (star A)) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    simp [evalMatrix, conjTransposePoly]
  | add p q hp hq =>
    simp only [evalMatrix, conjTransposePoly, MvPolynomial.eval₂_add, map_add, star_add] at hp hq ⊢
    rw [hp, hq]
  | mul_X p idx hp =>
    simp only [evalMatrix, conjTransposePoly, MvPolynomial.eval₂_mul, map_mul,
      MvPolynomial.eval₂_X, MvPolynomial.eval_X, star_mul'] at hp ⊢
    rw [hp, Matrix.star_apply, star_star]

/-- If $P$ is an LU-invariant polynomial, then so is $P^\dagger$. -/
@[category API, AMS 13 15 81]
theorem IsLUInvariantPoly.conjTransposePoly {P : MvPolynomial ((n × m) × (n × m)) ℂ}
    (hP : IsLUInvariantPoly P) : IsLUInvariantPoly (conjTransposePoly P) := by
  intro U_A hA U_B hB A
  rw [evalMatrix_conjTransposePoly, evalMatrix_conjTransposePoly]
  have hstar : star ((U_A ⊗ₖ U_B) * A * star (U_A ⊗ₖ U_B)) =
      (U_A ⊗ₖ U_B) * star A * star (U_A ⊗ₖ U_B) := by
    simp [Matrix.mul_assoc]
  rw [hstar, hP U_A hA U_B hB (star A)]

/-- Two matrices agree on all LU-invariant polynomials if and only if they agree on all
LU-invariant polynomials that take real values on every Hermitian matrix. -/
@[category API, AMS 13 15 81]
theorem forall_real_isLUInvariantPoly_iff {ρ σ : Matrix (n × m) (n × m) ℂ} :
    (∀ P, IsLUInvariantPoly P → (∀ H, H.IsHermitian → (evalMatrix P H).im = 0) →
      evalMatrix P ρ = evalMatrix P σ) ↔
    (∀ P, IsLUInvariantPoly P → evalMatrix P ρ = evalMatrix P σ) := by
  refine ⟨fun h P hP => ?_, fun h P hP _ => h P hP⟩
  let P_re : MvPolynomial ((n × m) × (n × m)) ℂ :=
    MvPolynomial.C (2 : ℂ)⁻¹ * (P + conjTransposePoly P)
  let P_im : MvPolynomial ((n × m) × (n × m)) ℂ :=
    MvPolynomial.C (-Complex.I / 2) * (P - conjTransposePoly P)
  have hP_re_inv : IsLUInvariantPoly P_re := by
    intro U_A hA U_B hB A
    have h1 := hP U_A hA U_B hB A
    have h2 := hP.conjTransposePoly U_A hA U_B hB A
    simp only [P_re, evalMatrix, map_mul, map_add, MvPolynomial.eval_C] at h1 h2 ⊢
    rw [h1, h2]
  have hP_im_inv : IsLUInvariantPoly P_im := by
    intro U_A hA U_B hB A
    have h1 := hP U_A hA U_B hB A
    have h2 := hP.conjTransposePoly U_A hA U_B hB A
    simp only [P_im, evalMatrix, map_mul, map_sub, MvPolynomial.eval_C] at h1 h2 ⊢
    rw [h1, h2]
  have hP_re_real : ∀ H : Matrix (n × m) (n × m) ℂ, H.IsHermitian → (evalMatrix P_re H).im = 0 := by
    intro H hH
    have hH' : star H = H := hH
    have hconj : evalMatrix (conjTransposePoly P) H = star (evalMatrix P H) := by
      rw [evalMatrix_conjTransposePoly, hH']
    have hev : evalMatrix P_re H = (2 : ℂ)⁻¹ * (evalMatrix P H + star (evalMatrix P H)) := by
      rw [← hconj]
      simp [P_re, evalMatrix]
    rw [hev]
    simp
  have hP_im_real : ∀ H : Matrix (n × m) (n × m) ℂ, H.IsHermitian → (evalMatrix P_im H).im = 0 := by
    intro H hH
    have hH' : star H = H := hH
    have hconj : evalMatrix (conjTransposePoly P) H = star (evalMatrix P H) := by
      rw [evalMatrix_conjTransposePoly, hH']
    have hev : evalMatrix P_im H = (-Complex.I / 2) * (evalMatrix P H - star (evalMatrix P H)) := by
      rw [← hconj]
      simp [P_im, evalMatrix]
    rw [hev]
    simp
  have hre := h P_re hP_re_inv hP_re_real
  have him := h P_im hP_im_inv hP_im_real
  have hdecomp : ∀ H : Matrix (n × m) (n × m) ℂ,
      evalMatrix P H = evalMatrix P_re H + Complex.I * evalMatrix P_im H := by
    intro H
    simp only [P_re, P_im, evalMatrix, map_mul, map_add, map_sub, MvPolynomial.eval_C]
    ring_nf
    simp [Complex.I_sq]
    ring
  rw [hdecomp ρ, hdecomp σ, hre, him]

end BipartiteAPI

section Multipartite

/-- The multipartite tensor (Kronecker) product $\bigotimes_{r=1}^k U_r$ of local operators acting
on $\bigotimes_{r=1}^k \mathbb{C}^{d_r}$. -/
def multiKronecker {k : ℕ} {d : Fin k → ℕ}
    (U : ∀ r : Fin k, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ :=
  Matrix.of fun i j => ∏ r : Fin k, U r (i r) (j r)

/-- Two $k$-partite matrices $\rho$ and $\sigma$ on $\bigotimes_{r=1}^k \mathbb{C}^{d_r}$ are
locally unitarily equivalent if there exist local unitaries $U_r \in U(d_r)$ such that
$\rho = \left(\bigotimes_{r=1}^k U_r\right) \sigma \left(\bigotimes_{r=1}^k U_r\right)^*$. -/
def MultiLUEquiv {k : ℕ} {d : Fin k → ℕ}
    (ρ σ : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ) : Prop :=
  ∃ U : ∀ r : Fin k, Matrix (Fin (d r)) (Fin (d r)) ℂ,
    (∀ r, U r ∈ Matrix.unitaryGroup (Fin (d r)) ℂ) ∧
    ρ = multiKronecker U * σ * star (multiKronecker U)

/-- A complex polynomial in the entries of a $k$-partite matrix is a multipartite local-unitary
invariant polynomial if it is invariant under conjugation by $\bigotimes_{r=1}^k U_r$ for all
local unitaries $U_r \in U(d_r)$. -/
def IsMultiLUInvariantPoly {k : ℕ} {d : Fin k → ℕ}
    (P : MvPolynomial ((∀ r : Fin k, Fin (d r)) × (∀ r : Fin k, Fin (d r))) ℂ) : Prop :=
  ∀ U : ∀ r : Fin k, Matrix (Fin (d r)) (Fin (d r)) ℂ,
    (∀ r, U r ∈ Matrix.unitaryGroup (Fin (d r)) ℂ) →
    ∀ A : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ,
      evalMatrix P (multiKronecker U * A * star (multiKronecker U)) = evalMatrix P A

/-- The multipartite tensor product of identity matrices is the identity matrix. -/
@[category API, AMS 15 81]
theorem multiKronecker_one {k : ℕ} {d : Fin k → ℕ} :
    multiKronecker (k := k) (d := d) (fun _ => 1) = 1 := by
  ext i j
  by_cases h : i = j
  · subst h
    simp [multiKronecker]
  · obtain ⟨r, hr⟩ : ∃ r, i r ≠ j r := Function.ne_iff.mp h
    simp only [multiKronecker, Matrix.of_apply, Matrix.one_apply, h, ↓reduceIte]
    exact Finset.prod_eq_zero (Finset.mem_univ r) (by simp [hr])

/-- The conjugate transpose of a multipartite tensor product is the tensor product of the
conjugate transposes. -/
@[category API, AMS 15 81]
theorem star_multiKronecker {k : ℕ} {d : Fin k → ℕ}
    (U : ∀ r : Fin k, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    star (multiKronecker U) = multiKronecker (fun r => star (U r)) := by
  ext i j
  simp [multiKronecker, Matrix.star_apply]

/-- Multiplication of multipartite tensor products acts factorwise. -/
@[category API, AMS 15 81]
theorem multiKronecker_mul {k : ℕ} {d : Fin k → ℕ}
    (U V : ∀ r : Fin k, Matrix (Fin (d r)) (Fin (d r)) ℂ) :
    multiKronecker U * multiKronecker V = multiKronecker (fun r => U r * V r) := by
  ext i j
  simp only [multiKronecker, Matrix.of_apply, Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum (fun r x => U r (i r) x * V r x (j r))).symm

/-- The multipartite tensor product of unitary matrices is unitary. -/
@[category API, AMS 15 20 81]
theorem multiKronecker_mem_unitaryGroup {k : ℕ} {d : Fin k → ℕ}
    {U : ∀ r : Fin k, Matrix (Fin (d r)) (Fin (d r)) ℂ}
    (hU : ∀ r, U r ∈ Matrix.unitaryGroup (Fin (d r)) ℂ) :
    multiKronecker U ∈ Matrix.unitaryGroup (∀ r : Fin k, Fin (d r)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff, star_multiKronecker, multiKronecker_mul]
  have h1 : (fun r => U r * star (U r)) = fun _ => 1 :=
    funext fun r => Matrix.mem_unitaryGroup_iff.mp (hU r)
  rw [h1, multiKronecker_one]

/-- Multipartite local-unitary equivalence is reflexive. -/
@[category API, AMS 15 20 81]
theorem MultiLUEquiv.refl {k : ℕ} {d : Fin k → ℕ}
    (ρ : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ) : MultiLUEquiv ρ ρ :=
  ⟨fun _ => 1, fun _ => one_mem _, by simp [multiKronecker_one]⟩

/-- Multipartite local-unitary equivalence is symmetric. -/
@[category API, AMS 15 20 81]
theorem MultiLUEquiv.symm {k : ℕ} {d : Fin k → ℕ}
    {ρ σ : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ}
    (h : MultiLUEquiv ρ σ) : MultiLUEquiv σ ρ := by
  obtain ⟨U, hU, rfl⟩ := h
  refine ⟨fun r => star (U r), fun r =>
    Matrix.mem_unitaryGroup_iff.mpr (by simpa using Matrix.mem_unitaryGroup_iff'.mp (hU r)), ?_⟩
  have hM := multiKronecker_mem_unitaryGroup hU
  rw [← star_multiKronecker, star_star]
  calc
    σ = 1 * σ * 1 := by simp
    _ = (star (multiKronecker U) * multiKronecker U) * σ *
          (star (multiKronecker U) * multiKronecker U) := by
      rw [Matrix.mem_unitaryGroup_iff'.mp hM]
    _ = star (multiKronecker U) * (multiKronecker U * σ * star (multiKronecker U)) *
          multiKronecker U := by
      simp [Matrix.mul_assoc]

/-- Multipartite local-unitary equivalence is transitive. -/
@[category API, AMS 15 20 81]
theorem MultiLUEquiv.trans {k : ℕ} {d : Fin k → ℕ}
    {ρ σ τ : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ}
    (h₁ : MultiLUEquiv ρ σ) (h₂ : MultiLUEquiv σ τ) : MultiLUEquiv ρ τ := by
  obtain ⟨U, hU, rfl⟩ := h₁
  obtain ⟨V, hV, rfl⟩ := h₂
  refine ⟨fun r => U r * V r, fun r => mul_mem (hU r) (hV r), ?_⟩
  rw [← multiKronecker_mul, star_mul]
  simp [Matrix.mul_assoc]

/-- Locally unitarily equivalent multipartite matrices agree on every multipartite LU-invariant
polynomial. -/
@[category API, AMS 13 15 81]
theorem MultiLUEquiv.evalMatrix_eq {k : ℕ} {d : Fin k → ℕ}
    {ρ σ : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ}
    (h : MultiLUEquiv ρ σ)
    {P : MvPolynomial ((∀ r : Fin k, Fin (d r)) × (∀ r : Fin k, Fin (d r))) ℂ}
    (hP : IsMultiLUInvariantPoly P) :
    evalMatrix P ρ = evalMatrix P σ := by
  obtain ⟨U, hU, rfl⟩ := h
  exact hP U hU σ

end Multipartite

/--
**Open Quantum Problem 3: Completeness of polynomial entanglement invariants.** Are polynomial
entanglement invariants complete for bipartite quantum states? That is, are two bipartite density
matrices $\rho$ and $\sigma$ on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ locally unitarily
equivalent if and only if every local-unitary invariant polynomial takes the same value on $\rho$
and $\sigma$?

Yes. By Onishchik and Vinberg [OV90, Chap. 3, §4, Theorem 3], the orbits of a compact linear group
acting on a finite-dimensional real vector space are separated by polynomial invariants. Applying
this to $U(d_A) \times U(d_B)$ acting by conjugation on the real vector space of Hermitian
matrices on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$ gives the result.
-/
@[category research solved, question, AMS 13 15 20 81]
theorem polynomial_entanglement_invariants :
    ∀ (dA dB : ℕ) (ρ σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ → IsDensityMatrix σ →
      ((∀ P, IsLUInvariantPoly P → evalMatrix P ρ = evalMatrix P σ) ↔ LUEquiv ρ σ) := by
  sorry

/--
**Open Quantum Problem 3, finite complete set.** For any fixed local dimensions $d_A, d_B$, there
exists a finite set of local-unitary invariant polynomials that separates local-unitary
equivalence classes of bipartite density matrices on $\mathbb{C}^{d_A} \otimes \mathbb{C}^{d_B}$.

This follows from completeness (`polynomial_entanglement_invariants`) together with Hilbert's
finiteness theorem for compact linear groups, which guarantees that the ring of invariant
polynomials is finitely generated.
-/
@[category research solved, AMS 13 15 20 81]
theorem polynomial_entanglement_invariants.variants.finite_set :
    ∀ (dA dB : ℕ),
      ∃ S : Finset (MvPolynomial ((Fin dA × Fin dB) × (Fin dA × Fin dB)) ℂ),
        (∀ P ∈ S, IsLUInvariantPoly P) ∧
        ∀ (ρ σ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
          IsDensityMatrix ρ → IsDensityMatrix σ →
          ((∀ P ∈ S, evalMatrix P ρ = evalMatrix P σ) ↔ LUEquiv ρ σ) := by
  sorry

/--
**Open Quantum Problem 3, multipartite generalization.** Are polynomial entanglement invariants
complete for $k$-partite quantum states on $\bigotimes_{r=1}^k \mathbb{C}^{d_r}$?

Yes. The same theorem of Onishchik and Vinberg [OV90, Chap. 3, §4, Theorem 3] applies to the
compact group $\prod_{r=1}^k U(d_r)$ acting by conjugation on the real vector space of Hermitian
matrices on $\bigotimes_{r=1}^k \mathbb{C}^{d_r}$.
-/
@[category research solved, question, AMS 13 15 20 81]
theorem polynomial_entanglement_invariants.variants.multipartite :
    ∀ (k : ℕ) (d : Fin k → ℕ)
      (ρ σ : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ),
      IsDensityMatrix ρ → IsDensityMatrix σ →
      ((∀ P, IsMultiLUInvariantPoly P → evalMatrix P ρ = evalMatrix P σ) ↔
        MultiLUEquiv ρ σ) := by
  sorry

/--
**Open Quantum Problem 3, multipartite finite complete set.** For any number of parties $k$ and
local dimensions $d_1, \dots, d_k$, there exists a finite set of multipartite local-unitary
invariant polynomials that separates local-unitary equivalence classes of $k$-partite density
matrices on $\bigotimes_{r=1}^k \mathbb{C}^{d_r}$.
-/
@[category research solved, AMS 13 15 20 81]
theorem polynomial_entanglement_invariants.variants.multipartite_finite_set :
    ∀ (k : ℕ) (d : Fin k → ℕ),
      ∃ S : Finset (MvPolynomial ((∀ r : Fin k, Fin (d r)) × (∀ r : Fin k, Fin (d r))) ℂ),
        (∀ P ∈ S, IsMultiLUInvariantPoly P) ∧
        ∀ (ρ σ : Matrix (∀ r : Fin k, Fin (d r)) (∀ r : Fin k, Fin (d r)) ℂ),
          IsDensityMatrix ρ → IsDensityMatrix σ →
          ((∀ P ∈ S, evalMatrix P ρ = evalMatrix P σ) ↔ MultiLUEquiv ρ σ) := by
  sorry

end OpenQuantumProblem3
