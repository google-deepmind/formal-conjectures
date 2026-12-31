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

The claim is false: an explicit 13-vertex connected counterexample (a hub adjacent to two disjoint
edges and three vertices of an 8-clique $K_8$) has $\mathrm{isolates}(G[A_\delta]) = 0$,
$|\{v : |N(v) \cap A_\Delta| = 1\}| = 0$, and $\gamma_t(G) \le 2$ (right-hand side $\le 4$), while
$\gamma_2(G) \ge 5$.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-15-000005"]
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
