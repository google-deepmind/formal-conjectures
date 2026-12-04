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
# Written on the Wall II - Conjecture 233

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj233)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture233

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 233](http://cms.uhd.edu/faculty/delavinae/research/wowII/all.html#conj233):

For a simple connected graph $G$,
$$\gamma_t(G) \ge \frac{2}{3} \left( 1 + \operatorname{ecc}(B) \right),$$
where $\gamma_t(G)$ is the total domination number, $B$ is the periphery (the vertices of
maximum eccentricity), and $\operatorname{ecc}(B)$ is the largest distance from a vertex outside
$B$ to $B$ ($0$ when $B$ contains every vertex).

The graph has at least two vertices: $K_1$ has no total dominating set.
-/
@[category research open, AMS 5]
theorem conjecture233 (G : SimpleGraph α) (h : G.Connected) :
    (2 / 3 : ℝ) * (1 + ecc G (maxEccentricityVertices G)) ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture233
