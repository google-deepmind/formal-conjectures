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
# Written on the Wall II - Conjecture 232

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture232

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/--
For a finite connected graph with at least two vertices, total domination is at least
half the sum of its radius and the eccentricity of its periphery. The eccentricity of
the periphery is the maximum distance of a vertex to that set.
-/
@[category research open, AMS 5]
theorem conjecture232 (G : SimpleGraph V) (hG : G.Connected) :
    ((G.radius.toNat : ℝ) + G.eccSet G.maxEccentricityVertices) / 2 ≤
      (G.totalDominationNumber : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture232
