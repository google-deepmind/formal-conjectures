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
# Distributed coloring and the local structure of unit-disk graphs

*Reference:* [arXiv:2106.12322](https://arxiv.org/abs/2106.12322)
**Distributed coloring and the local structure of unit-disk graphs**
by *Louis Esperet, Sébastien Julliot, Arnaud de Mesmay*
-/

@[expose] public section

namespace Arxiv.«2106.12322»

/-- The unit-disk graph of a family of points `p` in the Euclidean plane: two distinct vertices
are adjacent when their points are at distance at most $1$. -/
def unitDiskGraph {V : Type*} (p : V → EuclideanSpace ℝ (Fin 2)) : SimpleGraph V :=
  SimpleGraph.fromRel fun u v => dist (p u) (p v) ≤ 1

/-- **Conjecture 1.7** (Esperet–Julliot–de Mesmay). Every unit-disk graph $G$ has average degree
at most $4 \omega(G)$, where $\omega(G)$ is the clique number. The average degree is the sum of the
degrees divided by the number of vertices, so the statement is written without division. The
paper proves the weaker bound $5.68 \omega(G)$ and notes that the constant $4$ would be best
possible. -/
@[category research open, AMS 5 52]
theorem average_degree_unitDiskGraph_le {V : Type*} [Fintype V]
    (p : V → EuclideanSpace ℝ (Fin 2)) [DecidableRel (unitDiskGraph p).Adj] :
    ∑ v, (unitDiskGraph p).degree v ≤ 4 * (unitDiskGraph p).cliqueNum * Fintype.card V := by
  sorry

end Arxiv.«2106.12322»
