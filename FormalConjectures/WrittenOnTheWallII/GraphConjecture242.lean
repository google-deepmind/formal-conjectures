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
# Written on the Wall II - Conjecture 242

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture242

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/--
In a nontrivial finite tree, let $S$ be the vertices of degree two. The total
domination number is at least half the sum of the number of components induced by the
closed neighborhood of $S$ and the average vertex eccentricity.
-/
@[category research open, AMS 5]
theorem conjecture242 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree) :
    let S := G.closedNeighborhoodOf (G.verticesOfDegree 2)
    ((Nat.card (G.induce S).ConnectedComponent : ℝ) + G.averageEccentricity) / 2 ≤
      (G.totalDominationNumber : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture242
