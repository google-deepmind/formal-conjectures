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
# Written on the Wall II - Conjecture 258

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture258

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V] [Nontrivial V]

/--
For a finite connected graph with at least two vertices, let $e$ be the largest
number of vertices at even distance from a vertex, counting distance zero. The total
domination number is at least $2e/L_s(G)$, where $L_s(G)$ is the maximum number of
leaves of a spanning tree.
-/
@[category research open, AMS 5]
theorem conjecture258 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected) :
    let e : ℕ := Finset.univ.sup G.distEven
    2 * (e : ℝ) / G.Ls ≤ (G.totalDominationNumber : ℝ) := by
  sorry

end WrittenOnTheWallII.GraphConjecture258
