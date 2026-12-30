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
# Open Quantum Problem 18: Qubit bi-negativity

**Problem:** Prove that $\lvert \sigma^{T_2} \rvert^{T_2} \succeq 0$ for every two-qubit state
$\sigma$. Here $T_2$ is the partial transpose on the second qubit and $\lvert X \rvert$ is the
operator absolute value. The operator $\lvert \sigma^{T_2} \rvert^{T_2}$ is the *bi-negativity* of
$\sigma$.

Audenaert, De Moor, Vollbrecht and Werner [ADVW02] introduced the problem. Ishizaka [Is04] solved
it: the bi-negativity of every two-qubit state is positive semidefinite.

*References:*
- Open Quantum Problems, Problem 18: <https://oqp.iqoqi.oeaw.ac.at/qubit-bi-negativity>
- Formal Conjectures issue #3433:
  <https://github.com/google-deepmind/formal-conjectures/issues/3433>
- [ADVW02] K. Audenaert, B. De Moor, K. G. H. Vollbrecht and R. F. Werner,
  *Asymptotic relative entropy of entanglement for orthogonally invariant states*,
  Phys. Rev. A 66, 032310 (2002), [arXiv:quant-ph/0204143](https://arxiv.org/abs/quant-ph/0204143).
- [Is04] S. Ishizaka, *Binegativity and geometry of entangled states in two qubits*,
  Phys. Rev. A 69, 020301(R) (2004), [arXiv:quant-ph/0308056](https://arxiv.org/abs/quant-ph/0308056).
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace OpenQuantumProblem18

variable {n m : Type*}

/-- A density matrix is a positive semidefinite complex matrix with trace `1`. -/
def IsDensityMatrix {ι : Type*} [Fintype ι] (ρ : Matrix ι ι ℂ) : Prop :=
  ρ.PosSemidef ∧ ρ.trace = 1

/-- The partial transpose $X^{T_2}$ on the second factor, defined by
$(A \otimes B)^{T_2} = A \otimes B^\intercal$ on simple tensors and extended linearly. -/
def partialTranspose (X : Matrix (n × m) (n × m) ℂ) : Matrix (n × m) (n × m) ℂ :=
  fun i j => X (i.1, j.2) (j.1, i.2)

/-- The partial transpose is an involution. -/
@[category test, AMS 15 81]
theorem partialTranspose_partialTranspose (X : Matrix (n × m) (n × m) ℂ) :
    partialTranspose (partialTranspose X) = X := by
  ext i j
  simp [partialTranspose]

/-- The partial transpose of a Hermitian matrix is Hermitian, so its absolute value is defined by
the functional calculus. -/
@[category test, AMS 15 81]
theorem IsHermitian.partialTranspose {X : Matrix (n × m) (n × m) ℂ} (hX : X.IsHermitian) :
    (partialTranspose X).IsHermitian :=
  Matrix.IsHermitian.ext fun i j => by
    simpa [OpenQuantumProblem18.partialTranspose] using hX.apply (i.1, j.2) (j.1, i.2)

/--
**Open Quantum Problem 18.** For every two-qubit state $\sigma$, the bi-negativity
$\lvert \sigma^{T_2} \rvert^{T_2}$ is positive semidefinite. This was proved by Ishizaka [Is04].

The absolute value $\lvert X \rvert$ of the Hermitian matrix $X = \sigma^{T_2}$ is given by the
functional calculus for $x \mapsto \lvert x \rvert$. It equals $\sqrt{X^\dagger X}$.
-/
@[category research solved, AMS 15 81]
theorem qubit_binegativity :
    ∀ σ : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℂ, IsDensityMatrix σ →
      (partialTranspose (cfc (fun x : ℝ => |x|) (partialTranspose σ))).PosSemidef := by
  sorry

end OpenQuantumProblem18
