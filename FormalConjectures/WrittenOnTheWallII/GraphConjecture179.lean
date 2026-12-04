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
# Written on the Wall II - Conjecture 179

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj179)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture179

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 179](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj179):

For a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge \Delta(G) + \gamma(G) + \max_v l(v),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, $\Delta(G)$ is the maximum degree, $\gamma(G)$ is the
domination number and $l(v)$ is the independence number of the subgraph induced by the
neighbourhood of $v$.
-/
@[category research open, AMS 5]
theorem conjecture179 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let maxL := (Finset.univ.image (indepNeighborsCard G)).max' (by simp)
    (G.maxDegree : ℝ) + G.dominationNumber + maxL ≤ Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture179
