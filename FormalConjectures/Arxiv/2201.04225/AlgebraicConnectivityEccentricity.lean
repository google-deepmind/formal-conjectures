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
# New conjectures on algebraic connectivity and the Laplacian spread of graphs

*Reference:* [arXiv:2201.04225](https://arxiv.org/abs/2201.04225)
**New conjectures on algebraic connectivity and the Laplacian spread of graphs**
by *Wayne Barrett, Emily Evans, H. Tracy Hall, Mark Kempton*
-/

@[expose] public section

namespace Arxiv.«2201.04225»

open SimpleGraph

variable {V : Type*} [Fintype V]

open scoped Classical in
/--
The algebraic connectivity $\lambda_2(G)$ of a graph: the second smallest Laplacian eigenvalue,
written as the smallest Rayleigh quotient $x^T L x / x^T x$ of the Laplacian $L$ over nonzero
vectors $x$ orthogonal to the all-ones vector (which lies in the kernel of the Laplacian).
Here $x^T L x = \sum_{uv \in E} (x_u - x_v)^2$ is the sum over unordered edges, so the double sum
over ordered adjacent pairs is halved.
-/
noncomputable def algebraicConnectivity (G : SimpleGraph V) : ℝ :=
  sInf {r : ℝ | ∃ x : V → ℝ, x ≠ 0 ∧ ∑ v, x v = 0 ∧
    r = ((1 / 2) * ∑ u, ∑ v, if G.Adj u v then (x u - x v) ^ 2 else 0) / ∑ v, (x v) ^ 2}

/--
The vertices of eccentricity at least $3$.
-/
def farVertices (G : SimpleGraph V) : Set V :=
  {v | 3 ≤ G.eccent v}

/--
The lower bound $f_n(x) = \frac{n - x + 1 - \sqrt{(n - x + 1)^2 - 4(n - 2x)}}{2}$.
-/
noncomputable def lowerBound (n : ℕ) (x : ℝ) : ℝ :=
  ((n - x + 1) - Real.sqrt ((n - x + 1) ^ 2 - 4 * (n - 2 * x))) / 2

/--
**Conjecture 1.** For a graph $G$ on $n \ge 2$ vertices, with $D(G)$ the set of
vertices of eccentricity at least $3$ and $k = |D(G)| / 2$, we have
$\lambda_2(G) \ge \frac{n - k + 1 - \sqrt{(n - k + 1)^2 - 4(n - 2k)}}{2}$.

Proved and formalized in Lean 4 by Scott Brown
([PALOMAR-2026-12-24-000023](https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000023)).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000023"]
theorem algebraic_connectivity_lower_bound {n : ℕ} (hn : 2 ≤ n) (G : SimpleGraph (Fin n)) :
    lowerBound n ((farVertices G).ncard / 2 : ℝ) ≤ algebraicConnectivity G := by
  sorry

end Arxiv.«2201.04225»
