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
# Written on the Wall II - Conjecture 165

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open, with a proof submitted on
27 November 2026 that has not been reviewed. Ronak Patel's formal proof is registered on Palomar
(PALOMAR-2026-11-28-000019).
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture165

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nonempty α]

/--
WOWII [Conjecture 165](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected graph $G$,
$$L_s(G) \ge \left\lceil \sqrt{2 |N(M) \setminus M|} \right\rceil,$$
where $L_s(G)$ is the maximum number of leaves of a spanning tree, $M$ is the set of vertices
of maximum degree, and $N(M)$ is the set of vertices adjacent to a vertex of $M$.

The bound holds: Ronak Patel gave a formal proof.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-28-000019"]
theorem conjecture165 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    let M := Finset.univ.filter fun v => G.degree v = G.maxDegree
    let NM := Finset.univ.filter fun w => ∃ v ∈ M, G.Adj v w
    (⌈Real.sqrt (2 * (NM \ M).card)⌉ : ℝ) ≤ Ls G := by
  sorry

end WrittenOnTheWallII.GraphConjecture165
