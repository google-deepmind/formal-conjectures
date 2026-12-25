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
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (checked 9 December 2026) lists this conjecture as open, with a proof submitted on 26
November 2026 that has not been reviewed. Barlas Ardıç posted a proof in a preprint:
[doi:10.5281/zenodo.24696228](https://doi.org/10.5281/zenodo.24696228).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture183

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

open scoped Classical in
/--
WOWII [Conjecture 183](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge \Delta(G^2) + 2\operatorname{rad}(G^2),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, and $G^2$ is the square of $G$: two vertices are adjacent
in $G^2$ when their distance in $G$ is $1$ or $2$.

A Lean 4 proof of this statement exists, checked against formal-conjectures
commit e7cc25ef; a link to it will be added through the `formal_proof` attribute
once it is registered in the format required by this repository.

**Provenance.** An earlier candidate proof is recorded, not reviewed, in the WOWII register
(Mattia Calzavara, 26 November 2026); B. Ardıç posted a proof as a preprint
(doi:10.5281/zenodo.24696228, 30 November 2026).
The work was assisted by AI models.
-/
@[category research solved, AMS 5]
theorem conjecture183 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    ((graphSquare G).maxDegree : ℝ) + 2 * (graphSquare G).radius.toNat ≤ Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture183
