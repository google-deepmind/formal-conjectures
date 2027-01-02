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
# Written on the Wall II - Conjecture 182

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a submission that has
not been reviewed.

As in Conjecture 181, the degrees of the vertices of $B(G^2)$ are measured in $G^2$.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture182

open SimpleGraph

open scoped Classical in
/--
WOWII [Conjecture 182](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

For a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge \Delta(B(G^2)) + \mathrm{diam}(G),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, $G^2$ is the square of $G$, $B(G^2)$ is the set of vertices
of maximum eccentricity in $G^2$, and $\Delta(B(G^2))$ is the largest degree in $G^2$ of a vertex
of $B(G^2)$.

A Lean 4 proof of this statement by Samuel De Queiroz (assisted by AI models) is available at
[`proof182`](https://github.com/seryn33/wowii-lean/blob/3f1dd0633dbf216d7aeb21e6657e935a42fbf129/WowiiLean/WOWII182_183.lean#L1558),
with an [exact-type audit](https://github.com/seryn33/wowii-lean/blob/3f1dd0633dbf216d7aeb21e6657e935a42fbf129/Audit.lean#L14)
checked against `formal-conjectures` commit `e7cc25ef`.

**Provenance.** An earlier candidate proof is recorded, not reviewed, in the WOWII register
(Mark Claf, 4 December 2026).
-/
@[category research solved, AMS 5]
theorem conjecture182 {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]
    (G : SimpleGraph α) [DecidableRel G.Adj] (hG : G.Connected) :
    let H := graphSquare G
    let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
    ((B.sup fun v => H.degree v : ℕ) : ℝ) + G.diam ≤ Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture182
