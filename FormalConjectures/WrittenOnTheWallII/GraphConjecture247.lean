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
# Written on the Wall II - Conjecture 247

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture247

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/--
For a finite connected regular graph with at least two vertices, the total
domination number is at least twice the minimum number of vertex-disjoint paths
needed to cover the graph.

The cubic case was proved by DeLaViña, Liu, Pepper, Waller, and West in [Some Conjectures of
Graffiti.pc on Total Domination, Theorem
8](https://www.uhd.edu/documents/academics/sciences/total-dom-2007.pdf).
-/
@[category research open, AMS 5]
theorem conjecture247 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    {d : ℕ} (hregular : G.IsRegularOfDegree d) :
    2 * G.pathCoverNumber ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture247
