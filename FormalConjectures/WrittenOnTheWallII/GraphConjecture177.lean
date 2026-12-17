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
# Written on the Wall II - Conjecture 177

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. A proof was submitted on
20 November 2026 and has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture177

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 177](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$ on at least two vertices,
$$L_s(G) + b(G) \ge 2\alpha(G) + \sigma(G),$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $b(G)$ is the order of a
largest induced bipartite subgraph, $\alpha(G)$ is the independence number and $\sigma(G)$ is
the second smallest degree.

The source notes that Waller proved $L_s(G) + b(G) \ge 2\alpha(G) + 1$.

A Lean 4 proof of this statement exists, checked against formal-conjectures
commit e7cc25ef; a link to it will be added through the `formal_proof` attribute
once it is registered in the format required by this repository.

**Provenance.** Earlier candidate proofs are recorded, not reviewed, in the WOWII register
(Riku Sakaguchi, 20 November 2026).
The work was assisted by AI models.
-/
@[category research solved, AMS 5]
theorem conjecture177 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture177
