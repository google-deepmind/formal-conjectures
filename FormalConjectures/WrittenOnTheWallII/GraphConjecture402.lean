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
# Written on the Wall II - Conjecture 402

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 11 December 2026) lists this conjecture as open. Benjamin Senk refuted it:
[github.com/benjaminsenk/conjectures](https://github.com/benjaminsenk/conjectures/tree/main/graph-theory/chapter-01-wowii-402).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture402

open SimpleGraph

/--
WOWII [Conjecture 402](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on $n > 2$ vertices,
$$\gamma_2(G) \le 2 \left(\mathrm{isolates}(G[A_\delta]) + |\{v : |N(v) \cap A_\Delta| = 1\}|
  + \gamma_t(G)\right),$$
where $\gamma_2(G)$ is the 2-domination number (the minimum size of a set $D$ such that every
vertex outside $D$ has at least two neighbours in $D$), $A_\delta$ and $A_\Delta$ are the sets of
vertices of minimum and maximum degree, $\mathrm{isolates}(G[A_\delta])$ is the number of vertices
of $A_\delta$ with no neighbour in $A_\delta$, and $\gamma_t(G)$ is the total domination number.

The claim is false. A counterexample on 11 vertices has the edges 0-1, 0-8, 1-8, 2-3, 2-7, 2-8,
3-9, 3-10, 4-7, 4-9, 4-10, 5-6, 5-9, 5-10, 6-9, 6-10, 7-9, 7-10, 8-9 and 8-10 (graph6
`` J`??HR_Fw~? ``). Here $A_\delta = \{0, 1\}$ is an edge, the two vertices $9, 10$ of maximum degree
have the same neighbourhood, and $\{8, 9\}$ is a total dominating set, so the right side is
$2 (0 + 0 + 2) = 4$, while $\gamma_2 = 5$. No connected graph on at most 10 vertices is a
counterexample. For $t \ge 2$ there are counterexamples on $4t + 5$ vertices with $\gamma_2 = t + 3$
and right side $4$.
-/
@[category research solved, AMS 5]
theorem conjecture402 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 2 < Fintype.card α →
      let Ad := Finset.univ.filter fun v => G.degree v = G.minDegree
      let AD := Finset.univ.filter fun v => G.degree v = G.maxDegree
      G.kDominationNumber 2 ≤ 2 * ((Ad.filter fun v => ∀ u ∈ Ad, ¬ G.Adj v u).card +
        (Finset.univ.filter fun v => (AD.filter (G.Adj v)).card = 1).card +
        G.totalDominationNumber) := by
  sorry

end WrittenOnTheWallII.GraphConjecture402
