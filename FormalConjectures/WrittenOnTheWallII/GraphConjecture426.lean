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
# Written on the Wall II - Conjecture 426

Conjecture 426 (announced Dec. 8, 2010) states: let `G` be a connected graph on `n > 3` vertices
and `M` the set of vertices of maximum degree. Then `i(G) ≤ n - γ(G[N(M)])`, where `i(G)` is the
independent domination number, `γ` the domination number and `N(M)` the set of vertices adjacent
to at least one vertex of `M`.

The conjecture is true [Hu26], and the bound holds for every vertex set `M`. Let `J` be a maximal
independent subset of `M` and `I` a maximal independent set of `G` containing `J`. Every vertex of
`N(M) ∩ I` has a neighbour in `M \ J`, which lies in `N(M) \ I`; so `N(M) \ I` dominates
`G[N(M)]`, and `γ(G[N(M)]) ≤ n - |I| ≤ n - i(G)`. Stars attain the bound.

*References:*
- [E. DeLaViña, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
- [Hu26] D. Huang, [Independent domination and the neighbourhood of the maximum-degree vertices:
  Graffiti.pc Conjecture 426](https://github.com/p-form/wowii426-lean/blob/ada10fd054d01b261045217994c9fa040e5c1c17/wowii426.pdf), 2026.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture426

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- DeLaViña's `N(S)`: the union of open vertex neighborhoods. This may
intersect `S`. -/
def setNeighborhood (G : SimpleGraph α) [DecidableRel G.Adj] (S : Finset α) : Finset α :=
  Finset.univ.filter fun v => ∃ u ∈ S, G.Adj u v

/-- The set `M` of vertices of maximum degree. -/
def maxDegreeVertices (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter fun v => G.degree v = G.maxDegree

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 426](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
(announced Dec. 8, 2010): let `G` be a connected graph on `n > 3` vertices and `M` the vertices of
maximum degree. Then `i(G) ≤ n - γ(G[N(M)])`, where `i` is the independent domination number,
`γ` the domination number and `N(M)` the set of vertices adjacent to a vertex of `M`.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://github.com/p-form/wowii426-lean/blob/ada10fd054d01b261045217994c9fa040e5c1c17/WOWII426/Solution.lean#L196"]
theorem conjecture426 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected)
    (hn : 3 < Fintype.card α) :
    (G.indepDominationNumber : ℤ) ≤ Fintype.card α -
      (G.induce (setNeighborhood G (maxDegreeVertices G) : Set α)).dominationNumber := by
  sorry

-- Sanity checks

/-- In the triangle every vertex has maximum degree. -/
@[category test, AMS 5]
example : maxDegreeVertices (⊤ : SimpleGraph (Fin 3)) = Finset.univ := by decide

/-- In the triangle, `N({0}) = {1, 2}`. -/
@[category test, AMS 5]
example : setNeighborhood (⊤ : SimpleGraph (Fin 3)) {0} = {1, 2} := by decide

end WrittenOnTheWallII.GraphConjecture426
