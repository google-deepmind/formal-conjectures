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

The register (last updated 2 December 2026) lists this conjecture as open and notes that a proof
submitted on 20 November 2026 had not been reviewed. That note concerns the earlier submission;
the present status update is based on Humza Anwar's separately registered Lean 4 proof in Palomar.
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

A formal proof by Humza Anwar, developed with AI assistance, is registered in
[Palomar (PALOMAR-2026-12-24-000154, version 1)](https://palomar-registry.org/entry?id=PALOMAR-2026-12-24-000154&version=1).
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-24-000154"]
theorem conjecture177 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    2 * (G.indepNum : ℝ) + secondSmallestDegree G ≤ Ls G + b G := by
  sorry

end WrittenOnTheWallII.GraphConjecture177
