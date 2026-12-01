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
# $\det[(i-j)^2 + \delta_{ij}]_{1 \le i,j \le n}$

The sequence is the determinant of the $n \times n$ matrix
$[(i-j)^2 + \delta_{ij}]_{1 \le i,j \le n}$, where $\delta_{ij}$ is $1$ if $i = j$ and $0$
otherwise.

*References:*
- [A355175](https://oeis.org/A355175), Zhi-Wei Sun, 2022.
- [Fr26] S. Fried, *Proofs of several OEIS conjectures on determinants and permanents*,
  [arXiv:2606.09913](https://arxiv.org/abs/2606.09913), 2026.
-/

@[expose] public section

namespace OeisA355175

/-- The matrix $[(i-j)^m + \delta_{ij}]_{1 \le i,j \le n}$. -/
def mat (m n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j => (((i : ℕ) + 1 : ℤ) - ((j : ℕ) + 1 : ℤ)) ^ m + if i = j then 1 else 0

/-- $a(n) = \det[(i-j)^2 + \delta_{ij}]_{1 \le i,j \le n}$. -/
def a (n : ℕ) : ℤ := (mat 2 n).det

@[category test, AMS 11 15]
theorem a_0 : a 0 = 1 := by
  decide

@[category test, AMS 11 15]
theorem a_1 : a 1 = 1 := by
  decide

@[category test, AMS 11 15]
theorem a_2 : a 2 = 0 := by
  decide

@[category test, AMS 11 15]
theorem a_3 : a 3 = -9 := by
  decide

@[category test, AMS 11 15]
theorem a_4 : a 4 = 45 := by
  decide

/--
"Conjecture: a(n) = (n^2-4)*(n^2+2*n+3)*(n^5-2*n^4-n^3-28*n^2+60*n-90)/1080."
- Zhi-Wei Sun, Jun 28 2022.

Proved by S. Fried [Fr26]. Formal proof by Wentao Li, with AI assistance.
-/
@[category research solved, AMS 11 15, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000014"]
theorem conjecture :
    ∀ n : ℕ, (a n : ℚ) = ((n : ℚ) ^ 2 - 4) * ((n : ℚ) ^ 2 + 2 * n + 3) *
      ((n : ℚ) ^ 5 - 2 * (n : ℚ) ^ 4 - (n : ℚ) ^ 3 - 28 * (n : ℚ) ^ 2 + 60 * n - 90) / 1080 := by
  sorry

end OeisA355175

end
