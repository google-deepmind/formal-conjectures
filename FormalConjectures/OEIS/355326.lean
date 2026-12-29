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
# $\det[(i-j)^3 + \delta_{ij}]_{1 \le i,j \le n}$

The sequence is the determinant of the $n \times n$ matrix
$[(i-j)^3 + \delta_{ij}]_{1 \le i,j \le n}$, where $\delta_{ij}$ is $1$ if $i = j$ and $0$
otherwise.

*References:*
- [A355326](https://oeis.org/A355326), Zhi-Wei Sun, 2022.
- [Fr26] S. Fried, *Proofs of several OEIS conjectures on determinants and permanents*,
  [arXiv:2606.09913](https://arxiv.org/abs/2606.09913), 2026.
-/

@[expose] public section

namespace OeisA355326

/-- The matrix $[(i-j)^m + \delta_{ij}]_{1 \le i,j \le n}$. -/
def mat (m n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ^ m + if i = j then 1 else 0

/-- $a(n) = \det[(i-j)^3 + \delta_{ij}]_{1 \le i,j \le n}$. -/
def a (n : ℕ) : ℤ := (mat 3 n).det

@[category test, AMS 11 15]
theorem a_0 : a 0 = 1 := by
  decide

@[category test, AMS 11 15]
theorem a_1 : a 1 = 1 := by
  decide

@[category test, AMS 11 15]
theorem a_2 : a 2 = 2 := by
  decide

@[category test, AMS 11 15]
theorem a_3 : a 3 = 67 := by
  decide

@[category test, AMS 11 15]
theorem a_4 : a 4 = 2157 := by
  decide

/-- The polynomial
$P(x) = x^6 - 19x^5 + 123x^4 - 337x^3 + 12376x^2 - 44144x + 40000$ of Conjecture 1. -/
def poly (x : ℚ) : ℚ :=
  x ^ 6 - 19 * x ^ 5 + 123 * x ^ 4 - 337 * x ^ 3 + 12376 * x ^ 2 - 44144 * x + 40000

/--
"Conjecture 1: a(n) = 1 + P(n^2)*n^2*(n^2-1)/672000, where P(n) = n^6 - 19*n^5 + 123*n^4 -
337*n^3 + 12376*n^2 - 44144*n + 40000."
- Zhi-Wei Sun, Jun 28 2022.

Proved by S. Fried [Fr26]. Formal proof by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 11 15, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000014"]
theorem conjecture_1 :
    ∀ n : ℕ, (a n : ℚ) = 1 + poly ((n : ℚ) ^ 2) * (n : ℚ) ^ 2 * ((n : ℚ) ^ 2 - 1) / 672000 := by
  sorry

end OeisA355326

end
