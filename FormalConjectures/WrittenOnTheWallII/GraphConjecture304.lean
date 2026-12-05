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
# Written on the Wall II - Conjecture 304

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture304

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
For a finite connected graph on more than two vertices, twice its total
domination number is at most the sum of the frequency of maximum local independence
and the largest edge neighborhood size, both in the complement graph.
The complement has an edge so this maximum is defined.
-/
@[category research open, AMS 5]
theorem conjecture304 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 < Fintype.card V)
    (hcomplement : (Gᶜ).edgeSet.Nonempty) :
    let H := Gᶜ
    let A : Set V := {v | H.indepNeighborsCard v = H.maxLocalIndependence}
    2 * G.totalDominationNumber ≤ A.ncard + H.maxEdgeNeighborhoodSize := by
  sorry

end WrittenOnTheWallII.GraphConjecture304
