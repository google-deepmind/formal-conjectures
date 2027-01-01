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
# Group Spencer conjecture

Let $G$ be a finite group of order $n$ with left regular representation $\lambda$. There is a
universal constant $C > 0$, independent of $G$, and signs $\varepsilon\_g \in \{\pm 1\}$ with
$$\left\| \sum\_{g \in G} \varepsilon\_g \lambda(g) \right\| \le C \sqrt{n},$$
where $\|\cdot\|$ is the spectral norm. This is the Matrix Spencer conjecture
(`FormalConjectures/Randomstrasse/MatrixSpencer.lean`) for the $n$ matrices of the regular
representation. Bandeira, Kunisky, Mixon and Zeng proved it for simple groups; the abelian case
follows from Spencer's theorem.

The spectral norm of a real matrix $A$ is written as the operator norm of
`Matrix.toEuclideanCLM A` on `EuclideanSpace ℝ G`, which is the scoped
`Matrix.Norms.L2Operator` norm.

*References:*
- [A. S. Bandeira, *Welcome, and Matrix Discrepancy (problems 1-2)*, Randomstrasse 101](https://randomstrasse101.math.ethz.ch/posts/matrix-discrepancy/)
- [A. S. Bandeira, A. Kireeva, A. Maillard and A. Rödder, *Randomstrasse101: Open Problems of
  2024*, arXiv:2504.20539](https://arxiv.org/abs/2504.20539), Conjectures 1 and 2.
-/

@[expose] public section

namespace GroupSpencer

open Matrix

/-- The matrix of left multiplication by `g` in the left regular representation of `G`:
the permutation matrix sending the basis vector $e\_k$ to $e\_{gk}$, so its $(h, k)$ entry is
$1$ if $h = gk$ and $0$ otherwise. -/
def regularMatrix {G : Type*} [Group G] [DecidableEq G] (g : G) : Matrix G G ℝ :=
  of fun h k => if h = g * k then 1 else 0

/--
**Group Spencer conjecture** (Randomstrasse 101, Problem 2)

There is a universal constant $C > 0$ such that for every finite group $G$ of order $n$, with
left regular representation $\lambda$, there exist signs $\varepsilon\_g \in \{-1, +1\}$ with
$\left\|\sum\_{g \in G} \varepsilon\_g \lambda(g)\right\| \le C \sqrt{n}$.

The matrices $\lambda(g)$ are permutation matrices of spectral norm $1$
(`norm_regularMatrix`), but they are self-adjoint only when $g^2 = 1$
(`not_isHermitian_regularMatrix`), so the self-adjointness hypothesis of the Matrix Spencer
conjecture (`MatrixSpencer.matrix_spencer`) is not imposed. The right regular representation gives an equivalent statement, since it is
conjugate to the left one by the inversion permutation.
-/
@[category research open, AMS 5 15 20]
theorem group_spencer :
    ∃ C : ℝ, 0 < C ∧ ∀ (G : Type) [Group G] [Fintype G] [DecidableEq G],
      ∃ ε : G → ℝ, (∀ g, ε g = 1 ∨ ε g = -1) ∧
        ‖toEuclideanCLM (𝕜 := ℝ) (∑ g, ε g • regularMatrix g)‖ ≤
          C * Real.sqrt (Fintype.card G) := by
  sorry

open scoped Matrix.Norms.L2Operator

/-- `regularMatrix g` is Mathlib's permutation matrix of left multiplication by `g⁻¹`
(Mathlib's `permMatrix` convention places its ones where `σ i = j`). -/
@[category test, AMS 15 20]
theorem regularMatrix_eq_permMatrix {G : Type*} [Group G] [DecidableEq G] (g : G) :
    regularMatrix g = (Equiv.mulLeft g⁻¹).permMatrix ℝ := by
  ext h k
  simp only [regularMatrix, of_apply]
  simp [PEquiv.toMatrix_apply, eq_comm]
  exact if_congr
    ⟨fun e => by rw [e, inv_mul_cancel_left], fun e => by rw [e, mul_inv_cancel_left]⟩ rfl rfl

/-- `regularMatrix` is multiplicative, so it is the left regular representation. -/
@[category test, AMS 20]
theorem regularMatrix_mul {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g h : G) :
    regularMatrix (g * h) = regularMatrix g * regularMatrix h := by
  ext x y
  simp [regularMatrix, mul_apply, mul_assoc]

/-- Each regular-representation matrix has spectral norm $1$. -/
@[category test, AMS 15 20]
theorem norm_regularMatrix {G : Type*} [Group G] [Fintype G] [DecidableEq G] (g : G) :
    ‖regularMatrix g‖ = 1 := by
  have hu : (regularMatrix g)ᴴ * regularMatrix g = 1 := by
    ext x y
    simp [regularMatrix, mul_apply, one_apply, eq_comm]
  have h := l2_opNorm_conjTranspose_mul_self (regularMatrix g)
  rw [hu, ← diagonal_one, l2_opNorm_diagonal, pi_norm_const, norm_one] at h
  nlinarith [norm_nonneg (regularMatrix g)]

/-- The regular-representation matrix of an element of order $3$ is not self-adjoint. -/
@[category test, AMS 15 20]
theorem not_isHermitian_regularMatrix :
    ¬ (regularMatrix (Multiplicative.ofAdd (1 : ZMod 3))).IsHermitian := by
  intro h
  have h1 : ¬ ((1 : Multiplicative (ZMod 3)) = .ofAdd 1 * .ofAdd 1) := by decide
  have := congrFun (congrFun h (.ofAdd 1)) 1
  simp [regularMatrix, h1] at this

end GroupSpencer
