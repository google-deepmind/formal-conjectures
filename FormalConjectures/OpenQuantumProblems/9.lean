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
# Open Quantum Problem 9: Reduction criterion implies majorization?

**Problem:** Let $\rho_{AB}$ be a bipartite density matrix on $\mathbb{C}^{d_A} \otimes
\mathbb{C}^{d_B}$ with reduced states $\rho_A = \mathrm{tr}_B(\rho_{AB})$ and
$\rho_B = \mathrm{tr}_A(\rho_{AB})$. Does the **reduction criterion**
$$\rho_A \otimes I_B - \rho_{AB} \succeq 0 \quad \text{and} \quad I_A \otimes \rho_B - \rho_{AB} \succeq 0$$
imply the **majorization criterion**
$$\lambda(\rho_{AB}) \prec \lambda(\rho_A) \quad \text{and} \quad \lambda(\rho_{AB}) \prec \lambda(\rho_B)$$
(where the shorter eigenvalue vectors are padded with zeros to length $d_A d_B$)?

By the Hardy–Littlewood–Pólya theorem, majorization $p \prec q$ holds if and only if
$p = D q$ for some doubly stochastic matrix $D$. Since this characterization is invariant
under permutations of coordinates, it does not depend on the ordering of eigenvalues or
on the placement of the zero-padding entries.

Hiroshima [Hi03] solved this problem affirmatively: every bipartite density matrix
satisfying the reduction criterion satisfies the majorization criterion.

*References:*
- Open Quantum Problems, Problem 9:
  <https://oqp.iqoqi.oeaw.ac.at/reduction-criterion-implies-majorization>
- Solved Quantum Problems list:
  <https://oqp.iqoqi.oeaw.ac.at/solved-quantum-problems>
- Formal Conjectures issue #3415:
  <https://github.com/google-deepmind/formal-conjectures/issues/3415>
- O. Krüger and R. F. Werner,
  *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- M. Horodecki and P. Horodecki,
  *Reduction criterion of separability and limits for a class of distillation protocols*,
  Phys. Rev. A 59, 4206 (1999),
  [arXiv:quant-ph/9708015](https://arxiv.org/abs/quant-ph/9708015).
- M. A. Nielsen and J. Kempe,
  *Separable States Are More Disordered Globally than Locally*,
  Phys. Rev. Lett. 86, 5184 (2001),
  [arXiv:quant-ph/0011117](https://arxiv.org/abs/quant-ph/0011117).
- [Hi03] T. Hiroshima,
  *Majorization criterion for distillability of a bipartite quantum state*,
  Phys. Rev. Lett. 91, 057902 (2003),
  [arXiv:quant-ph/0303057](https://arxiv.org/abs/quant-ph/0303057).
-/

@[expose] public section

open scoped BigOperators Matrix ComplexOrder

namespace OpenQuantumProblem9

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- Partial trace over the second subsystem $B$: $(\mathrm{tr}_B \rho)_{i,j} = \sum_k \rho_{(i,k),(j,k)}$. -/
def partialTraceB {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Matrix (Fin dA) (Fin dA) ℂ :=
  fun i j => ∑ k : Fin dB, ρ (i, k) (j, k)

/-- Partial trace over the first subsystem $A$: $(\mathrm{tr}_A \rho)_{i,j} = \sum_k \rho_{(k,i),(k,j)}$. -/
def partialTraceA {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Matrix (Fin dB) (Fin dB) ℂ :=
  fun i j => ∑ k : Fin dA, ρ (k, i) (k, j)

/-- The partial trace over $B$ preserves Hermiticity. -/
@[category test, AMS 15 81]
theorem isHermitian_partialTraceB {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceB ρ).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simp only [partialTraceB, star_sum]
    exact Finset.sum_congr rfl fun k _ => hρ.apply (i, k) (j, k)

/-- The partial trace over $A$ preserves Hermiticity. -/
@[category test, AMS 15 81]
theorem isHermitian_partialTraceA {dA dB : ℕ}
    {ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ} (hρ : ρ.IsHermitian) :
    (partialTraceA ρ).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simp only [partialTraceA, star_sum]
    exact Finset.sum_congr rfl fun k _ => hρ.apply (k, i) (k, j)

/-- The partial trace over $B$ preserves the matrix trace. -/
@[category test, AMS 15 81]
theorem trace_partialTraceB {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (partialTraceB ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, partialTraceB, Fintype.sum_prod_type]

/-- The partial trace over $A$ preserves the matrix trace. -/
@[category test, AMS 15 81]
theorem trace_partialTraceA {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) :
    (partialTraceA ρ).trace = ρ.trace := by
  simp [Matrix.trace, Matrix.diag, partialTraceA, Fintype.sum_prod_type_right]

/-- A bipartite state $\rho_{AB}$ satisfies the **reduction criterion** if both
$\rho_A \otimes I_B - \rho_{AB} \succeq 0$ and $I_A \otimes \rho_B - \rho_{AB} \succeq 0$. -/
def SatisfiesReductionCriterion {dA dB : ℕ}
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) : Prop :=
  (Matrix.kroneckerMap (· * ·) (partialTraceB ρ) (1 : Matrix (Fin dB) (Fin dB) ℂ) - ρ).PosSemidef ∧
  (Matrix.kroneckerMap (· * ·) (1 : Matrix (Fin dA) (Fin dA) ℂ) (partialTraceA ρ) - ρ).PosSemidef

/-- Majorization of finite real vectors via the Hardy–Littlewood–Pólya characterization:
`p ≺ q` iff `p = D *ᵥ q` for some doubly stochastic matrix `D`. -/
def Majorized {ι : Type*} [Fintype ι] [DecidableEq ι] (p q : ι → ℝ) : Prop :=
  ∃ D ∈ doublyStochastic ℝ ι, D *ᵥ q = p

/-- Majorization is reflexive. -/
@[category test, AMS 15]
theorem Majorized.refl {ι : Type*} [Fintype ι] [DecidableEq ι] (p : ι → ℝ) :
    Majorized p p :=
  ⟨1, one_mem (doublyStochastic ℝ ι), by simp⟩

/-- Embed a vector indexed by `Fin dA` into `Fin dA × Fin dB` by zero-padding outside `p.2 = 0`. -/
def padLeft {dA dB : ℕ} [NeZero dB] (v : Fin dA → ℝ) : Fin dA × Fin dB → ℝ :=
  fun p => if p.2 = 0 then v p.1 else 0

/-- Embed a vector indexed by `Fin dB` into `Fin dA × Fin dB` by zero-padding outside `p.1 = 0`. -/
def padRight {dA dB : ℕ} [NeZero dA] (v : Fin dB → ℝ) : Fin dA × Fin dB → ℝ :=
  fun p => if p.1 = 0 then v p.2 else 0

/-- A Hermitian bipartite matrix $\rho_{AB}$ satisfies the **majorization criterion** if its
eigenvalue vector is majorized by the zero-padded eigenvalue vectors of both reduced states
$\rho_A = \mathrm{tr}_B(\rho_{AB})$ and $\rho_B = \mathrm{tr}_A(\rho_{AB})$. -/
noncomputable def SatisfiesMajorizationCriterion {dA dB : ℕ} [NeZero dA] [NeZero dB]
    (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ) (hρ : ρ.IsHermitian) : Prop :=
  Majorized hρ.eigenvalues (padLeft (isHermitian_partialTraceB hρ).eigenvalues) ∧
  Majorized hρ.eigenvalues (padRight (isHermitian_partialTraceA hρ).eigenvalues)

/--
**Open Quantum Problem 9 (Hiroshima [Hi03]).**
Does every finite-dimensional bipartite density matrix $\rho_{AB}$ that satisfies the reduction
criterion $\rho_A \otimes I_B - \rho_{AB} \succeq 0$ and $I_A \otimes \rho_B - \rho_{AB} \succeq 0$
also satisfy the majorization criterion $\lambda(\rho_{AB}) \prec \lambda(\rho_A)$ and
$\lambda(\rho_{AB}) \prec \lambda(\rho_B)$? Yes; proved by Hiroshima [Hi03].
-/
@[category research solved, question, AMS 15 81 94]
theorem reduction_criterion_implies_majorization :
    ∀ {dA dB : ℕ} [NeZero dA] [NeZero dB]
      (ρ : Matrix (Fin dA × Fin dB) (Fin dA × Fin dB) ℂ),
      IsDensityMatrix ρ → SatisfiesReductionCriterion ρ →
      ∀ (hρ : ρ.IsHermitian), SatisfiesMajorizationCriterion ρ hρ := by
  sorry

end OpenQuantumProblem9
