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
# Written on the Wall II - Conjecture 302

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture302

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
For a finite connected graph on more than two vertices, the total domination
number is at most the minimum number of vertices at even distance from a vertex plus
the number of vertices with maximum local independence in the complement graph.
Distance zero is even.
-/
@[category research open, AMS 5]
theorem conjecture302 (G : SimpleGraph V) (hG : G.Connected)
    (hn : 2 < Fintype.card V) :
    let H := Gᶜ
    let A : Set V := {v | H.indepNeighborsCard v = H.maxLocalIndependence}
    G.totalDominationNumber ≤ sInf (Set.range G.distEven) + A.ncard := by
  sorry

end WrittenOnTheWallII.GraphConjecture302
