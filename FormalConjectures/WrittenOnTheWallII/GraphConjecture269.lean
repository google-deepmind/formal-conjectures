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
# Written on the Wall II - Conjecture 269

*Reference:*
[E. DeLaVina, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html)

The register (last updated 2 December 2026) lists this conjecture as open. A counterexample was
submitted on 27 November 2026 and has not been reviewed.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture269

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α] [Nontrivial α]

/--
WOWII [Conjecture 269](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/index.html):

For a simple connected $C_4$-free graph $G$,
$$\gamma_t(G) \ge \left\lceil 1 + \operatorname{dist}_{\mathrm{avg}}(C) \right\rceil,$$
where $\gamma_t(G)$ is the total domination number, $C$ is the center (the vertices of minimum
eccentricity), and $\operatorname{dist}_{\mathrm{avg}}(C)$ is the average distance between two
distinct vertices of $C$ ($0$ when $C$ has one vertex). The graph contains no $4$-cycle, induced
or not.

The graph has at least two vertices: $K_1$ has no total dominating set.
-/
@[category research open, AMS 5]
theorem conjecture269 (G : SimpleGraph α) (h : G.Connected)
    (hC4 : ¬ ∃ a b c d : α, a ≠ b ∧ a ≠ c ∧ a ≠ d ∧ b ≠ c ∧ b ≠ d ∧ c ≠ d ∧
      G.Adj a b ∧ G.Adj b c ∧ G.Adj c d ∧ G.Adj d a) :
    ⌈1 + distAvgSet G G.center⌉ ≤ (G.totalDominationNumber : ℤ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture269
