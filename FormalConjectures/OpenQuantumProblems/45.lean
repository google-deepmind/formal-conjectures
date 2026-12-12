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
# Open Quantum Problem 45: Catalytic entropy conjecture

**Problem:** Let $\rho$ and $\rho'$ be states on a finite-dimensional system $S$ with
$H(\rho') > H(\rho)$ and $\operatorname{rank} \rho' \ge \operatorname{rank} \rho$, where $H$ is the
von Neumann entropy. Prove or disprove that there exist a state $\sigma$ on a finite-dimensional
system $C$ (the *catalyst*) and a unitary $U$ on $S \otimes C$ with
$$\operatorname{tr}_C [U (\rho \otimes \sigma) U^\dagger] = \rho', \qquad
\operatorname{tr}_S [U (\rho \otimes \sigma) U^\dagger] = \sigma.$$
If such $\sigma$ and $U$ exist, the *catalytic transition* $\rho \to \rho'$ is possible.

Boes, Eisert, Gallego, Müller and Wilming [BEGMW19] posed the conjecture. Wilming first proved an
approximate version, where $\operatorname{tr}_C [U (\rho \otimes \sigma) U^\dagger]$ is only
$\varepsilon$-close to $\rho'$ [Wi21]. He then proved the exact conjecture [Wi22].

*References:*
- Open Quantum Problems, Problem 45:
  <https://oqp.iqoqi.oeaw.ac.at/catalytic-entropy-conjecture>
- Formal Conjectures issue #3462:
  <https://github.com/google-deepmind/formal-conjectures/issues/3462>
- [BEGMW19] P. Boes, J. Eisert, R. Gallego, M. P. Müller and H. Wilming,
  *Von Neumann entropy from unitarity*, Phys. Rev. Lett. 122, 210402 (2019),
  [arXiv:1807.08773](https://arxiv.org/abs/1807.08773).
- [Wi21] H. Wilming, *Entropy and reversible catalysis*, Phys. Rev. Lett. 127, 260402 (2021),
  [arXiv:2012.05573](https://arxiv.org/abs/2012.05573).
- [Wi22] H. Wilming, *Correlations in typicality and an affirmative solution to the exact catalytic
  entropy conjecture*, Quantum 6, 858 (2022),
  [arXiv:2205.08915](https://arxiv.org/abs/2205.08915).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem45

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial trace $\operatorname{tr}_C$ over the second factor. -/
def traceRight (X : Matrix (n × m) (n × m) ℂ) : Matrix n n ℂ :=
  fun i j => ∑ c, X (i, c) (j, c)

/-- The partial trace $\operatorname{tr}_S$ over the first factor. -/
def traceLeft (X : Matrix (n × m) (n × m) ℂ) : Matrix m m ℂ :=
  fun a b => ∑ s, X (s, a) (s, b)

/-- The von Neumann entropy $H(\rho) = -\operatorname{tr} \rho \log \rho$, given by the functional
calculus for $x \mapsto -x \log x$. -/
noncomputable def vonNeumannEntropy [DecidableEq n] (ρ : Matrix n n ℂ) : ℝ :=
  (cfc Real.negMulLog ρ).trace.re

/-- The catalytic transition $\rho \to \rho'$ is possible if there are a finite-dimensional
catalyst state $\sigma$ and a unitary $U$ such that $U (\rho \otimes \sigma) U^\dagger$ has
marginals $\rho'$ and $\sigma$. -/
def IsCatalyticTransition {d : ℕ} (ρ ρ' : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (k : ℕ) (σ : Matrix (Fin k) (Fin k) ℂ), IsDensityMatrix σ ∧
    ∃ U ∈ Matrix.unitaryGroup (Fin d × Fin k) ℂ,
      traceRight (U * (ρ ⊗ₖ σ) * star U) = ρ' ∧ traceLeft (U * (ρ ⊗ₖ σ) * star U) = σ

omit [Fintype n] in
/-- $\operatorname{tr}_C (X \otimes Y) = (\operatorname{tr} Y) X$. -/
@[category test, AMS 15 81]
theorem traceRight_kronecker (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    traceRight (X ⊗ₖ Y) = Y.trace • X := by
  ext i j
  simp [traceRight, Matrix.trace, Finset.mul_sum, mul_comm]

omit [Fintype m] in
/-- $\operatorname{tr}_S (X \otimes Y) = (\operatorname{tr} X) Y$. -/
@[category test, AMS 15 81]
theorem traceLeft_kronecker (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    traceLeft (X ⊗ₖ Y) = X.trace • Y := by
  ext a b
  simp [traceLeft, Matrix.trace, Finset.sum_mul]

/-- Every state can be transformed into itself, with a trivial catalyst and $U = 1$. -/
@[category test, AMS 15 81]
theorem isCatalyticTransition_self {d : ℕ} {ρ : Matrix (Fin d) (Fin d) ℂ}
    (hρ : IsDensityMatrix ρ) : IsCatalyticTransition ρ ρ :=
  ⟨1, 1, ⟨Matrix.PosSemidef.one, by simp⟩, 1, one_mem _, by
    simp [traceRight_kronecker, traceLeft_kronecker, hρ.2]⟩

/--
**Open Quantum Problem 45, catalytic entropy conjecture.** If $H(\rho') > H(\rho)$ and
$\operatorname{rank} \rho' \ge \operatorname{rank} \rho$, then the catalytic transition
$\rho \to \rho'$ is possible. This was proved by Wilming [Wi22].
-/
@[category research solved, AMS 15 81 94]
theorem catalytic_entropy :
    ∀ (d : ℕ) (ρ ρ' : Matrix (Fin d) (Fin d) ℂ), IsDensityMatrix ρ → IsDensityMatrix ρ' →
      vonNeumannEntropy ρ < vonNeumannEntropy ρ' → ρ.rank ≤ ρ'.rank →
        IsCatalyticTransition ρ ρ' := by
  sorry

/--
The converse [Wi22, Conjecture 1]: if $\rho$ and $\rho'$ are not unitarily equivalent and the
catalytic transition $\rho \to \rho'$ is possible, then $H(\rho') > H(\rho)$ and
$\operatorname{rank} \rho' \ge \operatorname{rank} \rho$.
-/
@[category research solved, AMS 15 81 94]
theorem catalytic_entropy.variants.converse :
    ∀ (d : ℕ) (ρ ρ' : Matrix (Fin d) (Fin d) ℂ), IsDensityMatrix ρ → IsDensityMatrix ρ' →
      (∀ V ∈ Matrix.unitaryGroup (Fin d) ℂ, V * ρ * star V ≠ ρ') →
        IsCatalyticTransition ρ ρ' →
          vonNeumannEntropy ρ < vonNeumannEntropy ρ' ∧ ρ.rank ≤ ρ'.rank := by
  sorry

end OpenQuantumProblem45
