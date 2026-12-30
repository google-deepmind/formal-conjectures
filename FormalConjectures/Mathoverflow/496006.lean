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

Eisenstein constructed functions $f(r, n)$ and $g(r, n)$ using Jacobi symbols and trigonometric
matrices. Specifically, for an odd integer $n > 0$, define matrices $A_{(n+1)/2}(r)$ and
$B_{(n-1)/2}(r)$ involving cosines and sines. It is conjectured that $g(r, n) = \det(A) \det(B)$
equals the Jacobi symbol $\left(\frac{r}{n}\right)$ for integer $r$.

*References:*
- [mathoverflow/496006](https://mathoverflow.net/questions/496006), asked by user
  [*user136021*](https://mathoverflow.net/users/136021/user136021).
-/

@[expose] public section

namespace Mathoverflow496006

/-- The matrix $A_{(n+1)/2}(r)$ of dimension $(n+1)/2 \times (n+1)/2$. -/
noncomputable def A (n : ℕ) (r : ℤ) : Matrix (Fin ((n + 1) / 2)) (Fin ((n + 1) / 2)) ℝ :=
  Matrix.of fun i j =>
    if i.val = 0 ∧ j.val = 0 then 1 / Real.sqrt n
    else if i.val = 0 ∨ j.val = 0 then 2 / Real.sqrt n
    else (2 / Real.sqrt n) * Real.cos (2 * (i : ℝ) * (j : ℝ) * (r : ℝ) * Real.pi / (n : ℝ))

/-- The matrix $B_{(n-1)/2}(r)$ of dimension $(n-1)/2 \times (n-1)/2$. -/
noncomputable def B (n : ℕ) (r : ℤ) : Matrix (Fin ((n - 1) / 2)) (Fin ((n - 1) / 2)) ℝ :=
  Matrix.of fun i j =>
    (-1) ^ ((i.val + j.val + 1) : ℤ) * (2 / Real.sqrt n) *
      Real.sin (2 * ((i.val + 1) : ℝ) * ((j.val + 1) : ℝ) * (r : ℝ) * Real.pi / (n : ℝ))

/--
Conjecture that the product of the determinants of Eisenstein's matrices $A$ and $B$
equals the Jacobi symbol $(\frac{r}{n})$.
-/
@[category research open, AMS 11]
theorem g_eq_jacobi (n : ℕ) (hn : Odd n) (hn_pos : 0 < n) (r : ℤ) :
    Matrix.det (A n r) * Matrix.det (B n r) = (jacobiSym r n : ℝ) := by
  sorry

end Mathoverflow496006
