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
# Mathoverflow 496006

Eisenstein constructed a function $f(r, n)$ through Jacobi symbols. This question introduces
another function $g(r, n)$ using trigonometric matrices. Specifically, for an odd integer $n > 0$,
define matrices $A_{(n+1)/2}(r)$ and $B_{(n-1)/2}(r)$ involving cosines and sines. It is conjectured
that $g(r, n) = \det(A) \det(B)$ equals the Jacobi symbol $\left(\frac{r}{n}\right)$ for integer $r$.
For real $r$, it is further conjectured that $-1 \leq g(r, n) \leq 1$, and that, for $n > 1$,
$g(r, n) = \pm 1$ if and only if $r$ is an integer with
$\left(\frac{r}{n}\right) = \pm 1$.

*References:*
- [mathoverflow/496006](https://mathoverflow.net/questions/496006), asked by user
  [*eddy ardonne*](https://mathoverflow.net/users/eddy-ardonne).
-/

@[expose] public section

namespace Mathoverflow496006

/-- The matrix $A_{(n+1)/2}(r)$ of dimension $(n+1)/2 \times (n+1)/2$.
The entries $a_{0,i}$ and $a_{i,0}$ for $i > 0$ are $\sqrt{2}/\sqrt{n}$, correcting a typo in
MathOverflow 496006, which writes $2/\sqrt{n}$. -/
noncomputable def A (n : ℕ) (r : ℝ) : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1 / Real.sqrt n
    else if i.val = 0 ∨ j.val = 0 then Real.sqrt 2 / Real.sqrt n
    else (2 / Real.sqrt n) * Real.cos (2 * (i : ℝ) * (j : ℝ) * r * Real.pi / (n : ℝ))

/-- The matrix $B_{(n-1)/2}(r)$ of dimension $(n-1)/2 \times (n-1)/2$. -/
noncomputable def B (n : ℕ) (r : ℝ) : Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) ℝ :=
  Matrix.of fun i j =>
    (-1) ^ ((i.val + j.val + 1) : ℤ) * (2 / Real.sqrt n) *
      Real.sin (2 * ((i.val + 1) : ℝ) * ((j.val + 1) : ℝ) * r * Real.pi / (n : ℝ))

/--
Conjecture that the product of the determinants of the matrices $A$ and $B$
equals the Jacobi symbol $(\frac{r}{n})$.
-/
@[category research open, AMS 11]
theorem g_eq_jacobi (n : ℕ) (hn : Odd n) (hn_pos : 0 < n) (r : ℤ) :
    Matrix.det (A n (r : ℝ)) * Matrix.det (B n (r : ℝ)) = (jacobiSym r n : ℝ) := by
  sorry

/-- Conjecture: for every positive odd integer $n$ and every real $r$,
$-1 \leq g(r, n) \leq 1$, where $g(r, n) = \det(A) \det(B)$. -/
@[category research open, AMS 11]
theorem g_eq_jacobi.variants.bounds (n : ℕ) (hn : Odd n) (hn_pos : 0 < n) (r : ℝ) :
    -1 ≤ Matrix.det (A n r) * Matrix.det (B n r) ∧
      Matrix.det (A n r) * Matrix.det (B n r) ≤ 1 := by
  sorry

/-- Conjecture: for every odd integer $n > 1$ and every real $r$, $g(r, n) = \pm 1$ if and only if
$r$ is an integer whose Jacobi symbol $\left(\frac{r}{n}\right)$ is $\pm 1$. -/
@[category research open, AMS 11]
theorem g_eq_jacobi.variants.eq_one_or_neg_one (n : ℕ) (hn : Odd n) (hn_one : 1 < n) (r : ℝ) :
    (Matrix.det (A n r) * Matrix.det (B n r) = 1 ∨
      Matrix.det (A n r) * Matrix.det (B n r) = -1) ↔
      ∃ z : ℤ, r = (z : ℝ) ∧ (jacobiSym z n = 1 ∨ jacobiSym z n = -1) := by
  sorry

end Mathoverflow496006
