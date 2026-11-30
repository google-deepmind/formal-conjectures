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
# Written on the Wall II - Conjecture 259

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture259

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/--
In a finite connected graph with at least two vertices, let $M$ consist of the
vertices of maximum degree. The total domination number is at least
$2|N(M)\setminus M|/L_s(G)$, with $N(M)$ the open neighborhood of $M$.
-/
@[category research open, AMS 5]
theorem conjecture259 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    let M := G.verticesOfDegree G.maxDegree
    2 * ((G.openNeighborhoodOf M \ M).ncard : ℝ) / G.Ls ≤ (G.totalDominationNumber : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture259
