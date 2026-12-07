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
# Written on the Wall II - Conjecture 430c

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. A counterexample was
submitted on 28 November 2026 and has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture430c

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

open scoped Classical in
/--
WOWII [Conjecture 430c](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on $n > 3$ vertices,
$$i(G) \le \lambda_{\max}(G) \, \operatorname{res}(G^2) + \Delta(G[M]),$$
where $i(G)$ is the independent domination number (the minimum size of an independent dominating
set), $\lambda_{\max}(G)$ is the largest local independence number (the independence number of the
subgraph induced by the neighbourhood of a vertex), $\operatorname{res}$ is the residue
(Havel–Hakimi), $G^2$ is the square of $G$, $\Delta(H)$ is the maximum degree of $H$, and $M$ is the
set of vertices of maximum degree.
-/
@[category research open, AMS 5]
theorem conjecture430c (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
    let lmax := Finset.univ.sup (indepNeighborsCard G)
    G.indepDominationNumber ≤
      lmax * (graphSquare G).residue + (G.induce (↑M : Set α)).maxDegree := by
  sorry

end WrittenOnTheWallII.GraphConjecture430c
