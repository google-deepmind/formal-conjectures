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
# Written on the Wall II - Conjecture 281

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture281

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
For a finite connected graph on more than two vertices, the total domination
number is at most its matching number plus the number of vertices with minimum
local independence in the complement graph.
-/
@[category research open, AMS 5]
theorem conjecture281 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 < Fintype.card V) :
    let H := Gᶜ
    let A : Set V := {v | H.indepNeighborsCard v = H.minLocalIndependence}
    (G.totalDominationNumber : ℝ) ≤ A.ncard + G.matchingNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture281
