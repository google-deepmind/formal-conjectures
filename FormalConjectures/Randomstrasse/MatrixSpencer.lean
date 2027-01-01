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
# Matrix Spencer conjecture

There is a universal constant $C > 0$ such that for every positive integer $n$ and all
self-adjoint real $n \times n$ matrices $A\_1, \dots, A\_n$ with spectral norm $\|A\_i\| \le 1$,
$$\min\_{\varepsilon \in \{\pm 1\}^n} \left\| \sum\_{i=1}^n \varepsilon\_i A\_i \right\| \le C \sqrt{n}.$$

Non-commutative Khintchine gives the bound up to a factor $\sqrt{\log n}$, and the commutative
(simultaneously diagonalizable) case is Spencer's theorem. Bansal, Jiang and Meka proved the
conjecture for matrices of rank at most $n / \operatorname{polylog}(n)$. The special case of the
regular representation of a finite group is the Group Spencer conjecture
(`FormalConjectures/Randomstrasse/GroupSpencer.lean`).

The spectral norm of a real matrix $A$ is written as the operator norm of
`Matrix.toEuclideanCLM A` on `EuclideanSpace ℝ (Fin n)`, which is the scoped
`Matrix.Norms.L2Operator` norm (see `norm_toEuclideanCLM_eq` below).

*References:*
- [A. S. Bandeira, *Welcome, and Matrix Discrepancy (problems 1-2)*, Randomstrasse 101](https://randomstrasse101.math.ethz.ch/posts/matrix-discrepancy/)
- [A. S. Bandeira, A. Kireeva, A. Maillard and A. Rödder, *Randomstrasse101: Open Problems of
  2024*, arXiv:2504.20539](https://arxiv.org/abs/2504.20539), Conjectures 1 and 2.
-/

@[expose] public section

namespace MatrixSpencer

open Matrix

/--
**Matrix Spencer conjecture** (Randomstrasse 101, Problem 1)

There is a universal constant $C > 0$ such that for every positive integer $n$ and all
self-adjoint real $n \times n$ matrices $A\_1, \dots, A\_n$ with spectral norm $\|A\_i\| \le 1$,
there exist signs $\varepsilon\_i \in \{-1, +1\}$ with
$\left\|\sum\_i \varepsilon\_i A\_i\right\| \le C \sqrt{n}$.
-/
@[category research open, AMS 5 15]
theorem matrix_spencer :
    ∃ C : ℝ, 0 < C ∧ ∀ (n : ℕ), 0 < n → ∀ (A : Fin n → Matrix (Fin n) (Fin n) ℝ),
      (∀ i, (A i).IsHermitian) →
      (∀ i, ‖toEuclideanCLM (𝕜 := ℝ) (A i)‖ ≤ 1) →
      ∃ ε : Fin n → ℝ, (∀ i, ε i = 1 ∨ ε i = -1) ∧
        ‖toEuclideanCLM (𝕜 := ℝ) (∑ i, ε i • A i)‖ ≤ C * Real.sqrt n := by
  sorry

open scoped Matrix.Norms.L2Operator

/-- The norm used above is the spectral norm of the scoped instance `Matrix.Norms.L2Operator`. -/
@[category test, AMS 15]
theorem norm_toEuclideanCLM_eq {m : Type*} [Fintype m] [DecidableEq m] (A : Matrix m m ℝ) :
    ‖toEuclideanCLM (n := m) (𝕜 := ℝ) A‖ = ‖A‖ :=
  rfl

/-- The identity matrix has spectral norm $1$ (the Frobenius norm would give $\sqrt{n}$). -/
@[category test, AMS 15]
theorem norm_one_matrix (m : Type*) [Fintype m] [DecidableEq m] [Nonempty m] :
    ‖(1 : Matrix m m ℝ)‖ = 1 := by
  rw [← diagonal_one, l2_opNorm_diagonal, pi_norm_const, norm_one]

/-- The $2 \times 2$ all-ones matrix has spectral norm $2$ (the entrywise sup norm would
give $1$). -/
@[category test, AMS 15]
theorem norm_allOnes_two : ‖(of fun _ _ => 1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 2 := by
  set J : Matrix (Fin 2) (Fin 2) ℝ := of fun _ _ => 1
  have hJ : Jᴴ * J = (2 : ℝ) • J := by
    ext i j
    fin_cases i <;> fin_cases j <;> norm_num [J, mul_apply, Fin.sum_univ_two]
  have h := l2_opNorm_conjTranspose_mul_self J
  rw [hJ, norm_smul, Real.norm_two] at h
  have hne : ‖J‖ ≠ 0 := by
    rw [norm_ne_zero_iff]
    intro h0
    simpa [J] using congrFun (congrFun h0 0) 0
  exact (mul_right_cancel₀ hne h).symm

/-- For a single matrix $A\_1 = I\_1$ every signing has norm $1$, so `matrix_spencer` is not
vacuous and forces $C \ge 1$. -/
@[category test, AMS 15]
theorem single_identity_signing (ε : Fin 1 → ℝ) (hε : ∀ i, ε i = 1 ∨ ε i = -1) :
    ‖toEuclideanCLM (𝕜 := ℝ) (∑ i, ε i • (1 : Matrix (Fin 1) (Fin 1) ℝ))‖ = 1 := by
  rw [norm_toEuclideanCLM_eq]
  rcases hε 0 with h | h <;> simp [h]

end MatrixSpencer
