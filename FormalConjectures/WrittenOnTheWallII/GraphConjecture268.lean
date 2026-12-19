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
# Written on the Wall II - Conjecture 268

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture268

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/--
For a finite connected graph with at least two vertices, the total domination
number is at least the floor of one plus the mean positive distance between center
vertices. The mean is zero when there are no such pairs.

An informal proof appears in Section 2 of the preprint [Sharp Bounds on Total Domination and Mean
Center Distance in Four-Cycle-Free Graphs](https://hexagonmath.org/2611.01277v1) by Zhu and Wang.
The proof establishes the strict inequality between the mean center distance and the total
domination number, which implies the stated floor bound.
-/
@[category research open, AMS 5]
theorem conjecture268 (G : SimpleGraph V) (hG : G.Connected) :
    ⌊1 + G.distAvgSet G.center⌋₊ ≤ G.totalDominationNumber := by
  sorry

end WrittenOnTheWallII.GraphConjecture268
