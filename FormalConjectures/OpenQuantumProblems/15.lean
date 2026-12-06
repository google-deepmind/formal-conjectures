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
# Open Quantum Problem 15: Separability from spectrum

**Problem:** For which spectra $\lambda$ is every state $\rho$ on $\mathbb{C}^N \otimes \mathbb{C}^M$
with spectrum $\lambda$ separable?

A state $\rho$ is *absolutely separable*, or *separable from spectrum*, if $U \rho U^\dagger$ is
separable for every unitary $U$ [KZ01]. This depends only on the spectrum of $\rho$, so the problem
asks for a characterization of the absolutely separable spectra.

A separable state has a positive partial transpose (PPT). A state $\rho$ is *absolutely PPT* if
$U \rho U^\dagger$ is PPT for every unitary $U$. Hildebrand [Hi07] characterized the absolutely PPT
spectra by linear matrix inequalities. The problem page names the open question whether absolute
separability is equivalent to absolute PPT [AJR15]. We state this question as
`separability_from_spectrum`. The converse implication holds: see
`IsAbsolutelySeparable.isAbsolutelyPPT`.

*References:*
- Open Quantum Problems, Problem 15:
  <https://oqp.iqoqi.oeaw.ac.at/separability-from-spectrum>
- Formal Conjectures issue #3421:
  <https://github.com/google-deepmind/formal-conjectures/issues/3421>
- [KZ01] M. Kuś and K. Życzkowski, *Geometry of entangled states*,
  Phys. Rev. A 63, 032307 (2001), [arXiv:quant-ph/0006068](https://arxiv.org/abs/quant-ph/0006068).
- [VADD01] F. Verstraete, K. Audenaert, T. De Bie and B. De Moor,
  *Maximally entangled mixed states of two qubits*, Phys. Rev. A 64, 012316 (2001),
  [arXiv:quant-ph/0011110](https://arxiv.org/abs/quant-ph/0011110).
- [GB02] L. Gurvits and H. Barnum,
  *Largest separable balls around the maximally mixed bipartite quantum state*,
  Phys. Rev. A 66, 062311 (2002), [arXiv:quant-ph/0204159](https://arxiv.org/abs/quant-ph/0204159).
- [Hi07] R. Hildebrand, *Positive partial transpose from spectra*, Phys. Rev. A 76, 052325 (2007),
  [arXiv:quant-ph/0502170](https://arxiv.org/abs/quant-ph/0502170).
- [Jo13] N. Johnston, *Separability from spectrum for qubit-qudit states*,
  Phys. Rev. A 88, 062330 (2013), [arXiv:1309.2006](https://arxiv.org/abs/1309.2006).
- [AJR15] S. Arunachalam, N. Johnston and V. Russo,
  *Is absolute separability determined by the partial transpose?*,
  Quantum Inf. Comput. 15, 0694–0720 (2015), [arXiv:1405.5853](https://arxiv.org/abs/1405.5853).
-/

@[expose] public section

open scoped Matrix Kronecker ComplexOrder

namespace OpenQuantumProblem15

variable {n m : Type*} [Fintype n] [Fintype m]

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $\rho^\Gamma$ on the second factor, defined by
$(X \otimes Y)^\Gamma = X \otimes Y^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (ρ : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => ρ (i.1, j.2) (j.1, i.2)

/-- A state has a positive partial transpose (is PPT) if $\rho^\Gamma \succeq 0$. -/
def IsPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  (partialTranspose ρ).PosSemidef

/-- A state on $\mathbb{C}^n \otimes \mathbb{C}^m$ is separable if it is a convex combination
$\sum_i p_i\, \alpha_i \otimes \beta_i$ of products of density matrices. By Carathéodory's theorem,
finite sums suffice. -/
def IsSeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∃ (r : ℕ) (p : Fin r → ℝ) (α : Fin r → Matrix n n ℂ) (β : Fin r → Matrix m m ℂ),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, IsDensityMatrix (α i)) ∧
      (∀ i, IsDensityMatrix (β i)) ∧ ρ = ∑ i, p i • (α i ⊗ₖ β i)

variable [DecidableEq n] [DecidableEq m]

/-- A state $\rho$ is absolutely separable (separable from spectrum) if $U \rho U^\dagger$ is
separable for every unitary $U$. -/
def IsAbsolutelySeparable (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsSeparable (U * ρ * star U)

/-- A state $\rho$ is absolutely PPT (PPT from spectrum) if $U \rho U^\dagger$ is PPT for every
unitary $U$. -/
def IsAbsolutelyPPT (ρ : Matrix (n × m) (n × m) ℂ) : Prop :=
  ∀ U ∈ Matrix.unitaryGroup (n × m) ℂ, IsPPT (U * ρ * star U)

omit [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m] in
/-- The partial transpose of $X \otimes Y$ is $X \otimes Y^\intercal$. -/
@[category test, AMS 15 81]
theorem partialTranspose_kronecker (X : Matrix n n ℂ) (Y : Matrix m m ℂ) :
    partialTranspose (X ⊗ₖ Y) = X ⊗ₖ Yᵀ := by
  ext i j
  simp [partialTranspose]

omit [DecidableEq n] [DecidableEq m] in
/-- A product of density matrices is separable. -/
@[category test, AMS 15 81]
theorem isSeparable_kronecker {α : Matrix n n ℂ} {β : Matrix m m ℂ} (hα : IsDensityMatrix α)
    (hβ : IsDensityMatrix β) : IsSeparable (α ⊗ₖ β) :=
  ⟨1, fun _ => 1, fun _ => α, fun _ => β, fun _ => zero_le_one, by simp, fun _ => hα,
    fun _ => hβ, by simp⟩

omit [DecidableEq n] [DecidableEq m] in
/-- A separable state is PPT. -/
@[category API, AMS 15 81]
theorem IsSeparable.isPPT {ρ : Matrix (n × m) (n × m) ℂ} (h : IsSeparable ρ) : IsPPT ρ := by
  obtain ⟨r, p, α, β, hp, -, hα, hβ, rfl⟩ := h
  have : partialTranspose (∑ i, p i • (α i ⊗ₖ β i)) = ∑ i, p i • (α i ⊗ₖ (β i)ᵀ) := by
    ext x y
    simp [partialTranspose, Matrix.sum_apply]
  rw [IsPPT, this]
  exact Matrix.posSemidef_sum _ fun i _ => ((hα i).1.kronecker (hβ i).1.transpose).smul (hp i)

/-- An absolutely separable state is absolutely PPT. -/
@[category API, AMS 15 81]
theorem IsAbsolutelySeparable.isAbsolutelyPPT {ρ : Matrix (n × m) (n × m) ℂ}
    (h : IsAbsolutelySeparable ρ) : IsAbsolutelyPPT ρ :=
  fun U hU => (h U hU).isPPT

/--
**Open Quantum Problem 15, absolute PPT versus absolute separability.** Is every absolutely PPT
state on $\mathbb{C}^N \otimes \mathbb{C}^M$ absolutely separable?

A positive answer would reduce the characterization of absolutely separable spectra to Hildebrand's
characterization of absolutely PPT spectra [Hi07]. See [AJR15].
-/
@[category research open, question, AMS 15 81]
theorem separability_from_spectrum :
    ∀ (N M : ℕ) (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ), IsDensityMatrix ρ →
      IsAbsolutelyPPT ρ → IsAbsolutelySeparable ρ := by
  sorry

/--
Johnston [Jo13, Theorem 1]: on $\mathbb{C}^2 \otimes \mathbb{C}^M$, every absolutely PPT state is
absolutely separable.
-/
@[category research solved, AMS 15 81]
theorem separability_from_spectrum.variants.qubit_qudit :
    ∀ (M : ℕ) (ρ : Matrix (Fin 2 × Fin M) (Fin 2 × Fin M) ℂ), IsDensityMatrix ρ →
      IsAbsolutelyPPT ρ → IsAbsolutelySeparable ρ := by
  sorry

/--
Johnston [Jo13, Theorem 1]: for $M \ge 2$, a state on $\mathbb{C}^2 \otimes \mathbb{C}^M$ with
eigenvalues $\lambda_1 \ge \lambda_2 \ge \dots \ge \lambda_{2M} \ge 0$ is absolutely separable if
and only if $\lambda_1 \le \lambda_{2M-1} + 2\sqrt{\lambda_{2M-2}\lambda_{2M}}$. For $M = 2$ this is
the two-qubit criterion of Verstraete, Audenaert, De Bie and De Moor [VADD01, Theorem 1].

Every state with spectrum $\lambda$ is unitarily equivalent to the diagonal state with entries
$\lambda$, so we state the criterion for that state. The eigenvalues are indexed from $0$ here.
-/
@[category research solved, AMS 15 81]
theorem separability_from_spectrum.variants.qubit_qudit_spectrum (M : ℕ) (hM : 2 ≤ M)
    (l : Fin (2 * M) → ℝ) (hl : Antitone l) (hl0 : ∀ i, 0 ≤ l i) (hl1 : ∑ i, l i = 1) :
    IsAbsolutelySeparable (Matrix.diagonal fun x => (l (finProdFinEquiv x) : ℂ)) ↔
      l ⟨0, by omega⟩ ≤
        l ⟨2 * M - 2, by omega⟩ + 2 * √(l ⟨2 * M - 3, by omega⟩ * l ⟨2 * M - 1, by omega⟩) := by
  sorry

/--
Gurvits and Barnum [GB02, Corollary 3]: a state on $\mathbb{C}^N \otimes \mathbb{C}^M$ with purity
$\operatorname{tr} \rho^2 \le 1/(NM - 1)$ is separable. The purity is unitarily invariant, so such a
state is absolutely separable.
-/
@[category research solved, AMS 15 81]
theorem separability_from_spectrum.variants.purity (N M : ℕ)
    (ρ : Matrix (Fin N × Fin M) (Fin N × Fin M) ℂ) (hρ : IsDensityMatrix ρ)
    (h : (ρ * ρ).trace.re ≤ 1 / ((N : ℝ) * M - 1)) : IsAbsolutelySeparable ρ := by
  sorry

end OpenQuantumProblem15
