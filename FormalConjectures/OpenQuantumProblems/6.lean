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
# Open Quantum Problem 6: Nice error bases

**Problem:** A *unitary error basis* on $\mathbb{C}^d$ is a family of $d^2$ unitary $d \times d$
matrices that are pairwise orthogonal under the Hilbert–Schmidt inner product
$\mathrm{tr}(U_i^\dagger U_j) = d\,\delta_{ij}$. A *nice error basis* (Knill [Kn96]) is a unitary
error basis $\{U_g\}_{g \in G}$ indexed by a finite group $G$ of order $d^2$ such that $U_1 = I$
and $U_g U_h = \omega(g, h)\, U_{gh}$ for unit-modulus phases $\omega(g, h) \in \mathbb{C}$.

Is every nice error basis equivalent (up to simultaneous unitary conjugation) to a *monomial*
(shift-and-multiply) basis, where every matrix has exactly one nonzero entry in each row and
column?

Klappenecker and Rötteler [KR03] solved this problem negatively: there exist nice error bases
that are not equivalent to any monomial (shift-and-multiply) error basis.

*References:*
- Open Quantum Problems, Problem 6:
  <https://oqp.iqoqi.oeaw.ac.at/nice-error-bases>
- Solved Quantum Problems list:
  <https://oqp.iqoqi.oeaw.ac.at/solved-quantum-problems>
- Formal Conjectures issue #3412:
  <https://github.com/google-deepmind/formal-conjectures/issues/3412>
- O. Krüger and R. F. Werner,
  *Some Open Problems in Quantum Information Theory*,
  [arXiv:quant-ph/0504166](https://arxiv.org/abs/quant-ph/0504166) (2005).
- [Kn96] E. Knill,
  *Group Representations, Error Bases and Quantum Codes*,
  [arXiv:quant-ph/9608049](https://arxiv.org/abs/quant-ph/9608049) (1996).
- R. F. Werner,
  *All Teleportation and Dense Coding Schemes*,
  J. Phys. A: Math. Gen. 34, 7081 (2001),
  [arXiv:quant-ph/0003070](https://arxiv.org/abs/quant-ph/0003070).
- A. Klappenecker and M. Rötteler,
  *Beyond Stabilizer Codes I: Nice Error Bases*,
  IEEE Trans. Inform. Theory 48, 2392–2395 (2002),
  [arXiv:quant-ph/0010082](https://arxiv.org/abs/quant-ph/0010082).
- [KR03] A. Klappenecker and M. Rötteler,
  *On the Monomiality of Nice Error Bases*,
  IEEE Trans. Inform. Theory 51, 1084–1089 (2005),
  [arXiv:quant-ph/0301078](https://arxiv.org/abs/quant-ph/0301078).
-/

@[expose] public section

open scoped Matrix

namespace OpenQuantumProblem6

/-- A family of $d \times d$ unitary matrices indexed by a finite type $\iota$ of cardinality $d^2$
is a **unitary error basis** if its elements are orthogonal under the Hilbert–Schmidt inner
product: $\mathrm{tr}(U_i^\dagger U_j) = d\,\delta_{ij}$. -/
def IsUnitaryErrorBasis {d : ℕ} {ι : Type} [Fintype ι] [DecidableEq ι]
    (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  Fintype.card ι = d ^ 2 ∧
  ∀ i j : ι,
    ((U i : Matrix (Fin d) (Fin d) ℂ)ᴴ * (U j : Matrix (Fin d) (Fin d) ℂ)).trace =
      if i = j then (d : ℂ) else 0

/-- A **nice error basis** (Knill [Kn96]) on $\mathbb{C}^d$ is a unitary error basis indexed by a
finite group $G$ of order $d^2$ satisfying $U_1 = I$ and $U_g U_h = \omega(g, h) U_{gh}$ for
scalar phases $\omega(g, h) \in \mathbb{C}$ of modulus $1$. -/
def IsNiceErrorBasis {d : ℕ} {G : Type} [Group G] [Fintype G] [DecidableEq G]
    (U : G → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  IsUnitaryErrorBasis U ∧
  (U 1 : Matrix (Fin d) (Fin d) ℂ) = 1 ∧
  ∀ g h : G, ∃ ω : ℂ, ‖ω‖ = 1 ∧
    (U g : Matrix (Fin d) (Fin d) ℂ) * (U h : Matrix (Fin d) (Fin d) ℂ) =
      ω • (U (g * h) : Matrix (Fin d) (Fin d) ℂ)

/-- A $d \times d$ complex matrix is **monomial** (generalized permutation matrix) if each row
and each column has exactly one nonzero entry, i.e., $M_{i,j} = \delta_{j,\sigma(i)} c_i$ for a
permutation $\sigma$ and nonzero scalars $c_i$. -/
def IsMonomialMatrix {d : ℕ} (M : Matrix (Fin d) (Fin d) ℂ) : Prop :=
  ∃ (σ : Equiv.Perm (Fin d)) (c : Fin d → ℂ),
    (∀ i, c i ≠ 0) ∧ ∀ i j, M i j = if j = σ i then c i else 0

/-- A family of unitary matrices is **monomial** (equivalently, of shift-and-multiply type) if
there exists a single unitary change of basis $V$ conjugating every matrix in the family to a
monomial matrix. -/
def IsMonomialBasis {d : ℕ} {ι : Type} (U : ι → Matrix.unitaryGroup (Fin d) ℂ) : Prop :=
  ∃ V : Matrix.unitaryGroup (Fin d) ℂ,
    ∀ i : ι,
      IsMonomialMatrix
        ((V : Matrix (Fin d) (Fin d) ℂ) * (U i : Matrix (Fin d) (Fin d) ℂ) *
          (V : Matrix (Fin d) (Fin d) ℂ)ᴴ)

/-- The identity matrix is monomial. -/
@[category test, AMS 15]
theorem isMonomialMatrix_one (d : ℕ) :
    IsMonomialMatrix (1 : Matrix (Fin d) (Fin d) ℂ) := by
  refine ⟨Equiv.refl _, fun _ => 1, fun _ => one_ne_zero, fun i j => ?_⟩
  simp [Matrix.one_apply, eq_comm]

/-- In dimension $d = 1$, the trivial group yields a nice error basis which is monomial. -/
@[category test, AMS 20 81]
theorem exists_monomial_nice_error_basis_one :
    ∃ U : PUnit → Matrix.unitaryGroup (Fin 1) ℂ,
      IsNiceErrorBasis U ∧ IsMonomialBasis U := by
  refine ⟨fun _ => 1, ⟨⟨by simp, fun i j => ?_⟩, rfl, fun g h => ⟨1, by simp⟩⟩,
    ⟨1, fun _ => by simpa using isMonomialMatrix_one 1⟩⟩
  have hij : i = j := Subsingleton.elim i j
  simp [hij]

/--
**Open Quantum Problem 6 (Klappenecker–Rötteler [KR03]).**
Not every nice error basis is of shift-and-multiply (monomial) type: there exist a positive
dimension $d$, a finite index group $G$ of order $d^2$, and a nice error basis
$U : G \to U(d)$ that is not unitarily equivalent to any monomial basis.
-/
@[category research solved, AMS 20 81 94]
theorem exists_non_monomial_nice_error_basis :
    ∃ (d : ℕ) (_ : 0 < d) (G : Type) (_ : Group G) (_ : Fintype G) (_ : DecidableEq G)
      (U : G → Matrix.unitaryGroup (Fin d) ℂ),
      IsNiceErrorBasis U ∧ ¬ IsMonomialBasis U := by
  sorry

end OpenQuantumProblem6
