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
# Written on the Wall II - Conjecture 326

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 26
November 2026 that has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture326

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/--
WOWII [Conjecture 326](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

Let $G$ be a simple connected graph on $n > 1$ vertices, and let $S$ be the set of vertices of
degree 2. If
$$3 \mu(G) \le |E(G[S])|,$$
then $G$ is well totally dominated. Here $\mu(G)$ is the matching number, and $G$ is well totally
dominated if all its minimal total dominating sets have the same size.

The hypothesis holds only for the triangle $K_3$. Every component $K$ of $H = G[S]$ is a path
or a cycle, so $|E(K)| \le 3\mu(K)$, with equality only for isolated vertices and triangles.
Hence $|E(H)| \le 3\mu(H) \le 3\mu(G)$, and the hypothesis forces equality. As $\mu(G) \ge 1$,
$H$ contains a triangle whose vertices have degree $2$ in $G$, so $G = K_3$. All minimal total
dominating sets of $K_3$ have size $2$.
-/
@[category research solved, AMS 5]
theorem conjecture326 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 1 < Fintype.card α)
    (hG : 3 * G.matchingNumber ≤
      ((internalEdges G (Finset.univ.filter fun v => G.degree v = 2)).card : ℝ)) :
    IsWellTotallyDominated G := by
  sorry

end WrittenOnTheWallII.GraphConjecture326
