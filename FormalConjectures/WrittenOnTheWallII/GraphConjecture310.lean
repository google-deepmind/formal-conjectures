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
# Written on the Wall II - Conjecture 310

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

The proof and its formalization were developed with OpenAI Codex.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture310

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

set_option linter.style.formal_proof_palomar false in
/--
For a finite connected graph on more than two vertices, the total domination
number is at most the ceiling of one plus one third of the smallest total distance
from a vertex to all vertices.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://github.com/raidwaleed/formal-conjectures/blob/cbe549d1facbe8ec783e8ca4d70eee4e9d188c93/FormalConjectures/WrittenOnTheWallII/GraphConjecture310.lean#L148"]
theorem conjecture310 (G : SimpleGraph V) (hG : G.Connected) (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ ⌈1 + (G.minTotalDistance : ℝ) / 3⌉₊ := by
  sorry

end WrittenOnTheWallII.GraphConjecture310
