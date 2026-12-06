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
# Written on the Wall II - Conjecture 344

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture344

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
In a finite tree on more than two vertices, let $L$ be the leaves. The total
domination number is at most the annihilation number of the complement minus one
plus the number of components induced by the closed neighborhood of $L$.
-/
@[category research open, AMS 5]
theorem conjecture344 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.IsTree)
    (hn : 2 < Fintype.card V) :
    let S := G.closedNeighborhoodOf (G.pendantVertices : Set V)
    G.totalDominationNumber + 1 ≤ (Gᶜ).annihilationNumber +
      Nat.card (G.induce S).ConnectedComponent := by
  sorry

end WrittenOnTheWallII.GraphConjecture344
