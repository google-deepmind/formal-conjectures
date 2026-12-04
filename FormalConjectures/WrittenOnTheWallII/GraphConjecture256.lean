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
# Written on the Wall II - Conjecture 256

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj256)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture256

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 256](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj256):

For a simple connected graph $G$,
$$\gamma_t(G) \ge \frac{2 |N(A)|}{\max_e |N(e)|},$$
where $\gamma_t(G)$ is the total domination number, $A$ is the set of vertices of minimum
degree, $N(A)$ is the set of vertices adjacent to a vertex of $A$, and $N(e)$ is the set of
vertices adjacent to an end of the edge $e$.

The graph has at least two vertices: $K_1$ has no total dominating set.
-/
@[category research open, AMS 5]
theorem conjecture256 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let A := Finset.univ.filter fun v => G.degree v = G.minDegree
    let NA := Finset.univ.filter fun w => ∃ v ∈ A, G.Adj v w
    2 * (NA.card : ℝ) / G.maxEdgeNeighborhoodCard ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture256
