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
# Written on the Wall II - Conjecture 184

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a refutation submitted on
30 November 2026 that has not been reviewed. Mattia Calzavara refuted it in a preprint:
[doi:10.5281/zenodo.24659187](https://doi.org/10.5281/zenodo.24659187).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture184

open SimpleGraph

open scoped Classical in
set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 184](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)
claims that for a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge \Delta(G^2) + 2 \, \mathrm{dist}_{\mathrm{avg}}(B(G^2), V(G^2)),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, $G^2$ is the square of $G$, $B(G^2)$ is the set of vertices
of maximum eccentricity in $G^2$, and $\mathrm{dist}_{\mathrm{avg}}(B, V)$ is the average of the
distances in $G^2$ from a vertex of $B$ to the other vertices.

The claim is false: Mattia Calzavara gave counterexamples. The smallest one in the preprint's
one-bridge family has 17 vertices, with $L_s + b = 19$ and right side $19 + 1/64$. The preprint
does not determine the smallest counterexample overall.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/shaivsaga/formal-conjectures-proofs/blob/d50b61d12aae32173f996c9bf6cafcbbeae4b4bd/proofs/WrittenOnTheWallII/GraphConjecture184/Solution.lean",
  formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-19-000147&version=1"]
theorem conjecture184 :
    ¬ ∀ (α : Type) [Fintype α] [DecidableEq α] (G : SimpleGraph α) [DecidableRel G.Adj],
      G.Connected → 1 < Fintype.card α →
      let H := graphSquare G
      let B := Finset.univ.filter fun v => v ∈ H.maxEccentricityVertices
      (H.maxDegree : ℝ) +
          2 * ((∑ u ∈ B, ∑ v, (H.dist u v : ℝ)) / (B.card * (Fintype.card α - 1))) ≤
        Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture184
