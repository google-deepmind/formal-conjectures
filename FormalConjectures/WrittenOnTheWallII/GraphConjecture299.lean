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
# Written on the Wall II - Conjecture 299

*Reference:* [Ermelinda DeLaVina, Written on the Wall II](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture299

open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/--
For a finite connected graph on more than two vertices, the total domination
number is at most its annihilation number plus the number of vertices of degree two.

For minimum degree two this follows from Jakovac's bound $\gamma_t(G) \leq a(G)+1$.
The same paper recalls the stronger bound $\gamma_t(G) \leq a(G)$ for minimum degree
at least three. See [Settling the total domination-annihilation conjecture for graphs
with minimum degree two](https://arxiv.org/abs/2609.10795v2).
-/
@[category research open, AMS 5]
theorem conjecture299 (G : SimpleGraph V) [DecidableRel G.Adj] (hG : G.Connected)
    (hn : 2 < Fintype.card V) :
    G.totalDominationNumber ≤ G.annihilationNumber + (G.verticesOfDegree 2).ncard := by
  sorry

end WrittenOnTheWallII.GraphConjecture299
