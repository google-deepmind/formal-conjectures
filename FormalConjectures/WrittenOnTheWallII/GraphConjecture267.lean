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
# Written on the Wall II - Conjecture 267

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture267

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/--
In a finite connected graph with at least two vertices and girth at least five,
let $A$ be the vertices of minimum degree. The total domination number is at least the
ceiling of the mean positive distance from vertices of $A$ to vertices of $G$.
The girth is the length of a smallest cycle, so the girth hypothesis applies to
graphs containing a cycle.
-/
@[category research open, AMS 5]
theorem conjecture267 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hgirth : 5 ≤ G.girth) :
    ⌈G.distAvgFromSet (G.verticesOfDegree G.minDegree)⌉₊ ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture267
