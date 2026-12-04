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
# Written on the Wall II - Conjecture 183

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj183)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture183

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open scoped Classical in
/--
WOWII [Conjecture 183](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj183):

For a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge \Delta(G^2) + 2\operatorname{rad}(G^2),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, and $G^2$ is the square of $G$: two vertices are adjacent
in $G^2$ when their distance in $G$ is $1$ or $2$.
-/
@[category research open, AMS 5]
theorem conjecture183 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture183
