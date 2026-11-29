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
# Written on the Wall II - Conjecture 162

Conjecture 162 (announced Aug. 8, 2005) states that every simple connected graph `G` satisfies
`Ls(G) ≥ (freq of minimum of λ(v)) * FLOOR[1/δ(G)]`. Here `Ls(G)` is the maximum number of
leaves of a spanning tree, `λ(v)` is the independence number of the subgraph induced by the
neighbourhood of `v`, and `δ(G)` is the minimum degree.

The conjecture is true [Hu26]. A connected graph that is not complete has a spanning tree in
which every simplicial vertex is a leaf. When `δ(G) = 1`, the vertices of minimum local
independence are exactly the simplicial vertices. When `δ(G) ≥ 2`, the right-hand side is `0`.

*References:*
- [E. DeLaViña, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
- [Hu26] D. Huang, [Simplicial leaves and Graffiti.pc Conjecture 162](https://github.com/ihateSAS/wowii162-lean/blob/b0abb4055b3c8d0a2e3419f9957b92810e105ff6/wowii162.pdf), 2026.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture162

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- The frequency of the minimum of the local independence number: the number of vertices `v`
at which `indepNeighborsCard G v` is smallest. -/
noncomputable def freqMinIndepNeighbors (G : SimpleGraph α) : ℕ :=
  (Finset.univ.filter fun v => ∀ w, indepNeighborsCard G v ≤ indepNeighborsCard G w).card

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 162](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)

If `G` is a simple connected graph, then
`Ls(G) ≥ (freq of minimum of λ(v)) * FLOOR[1/δ(G)]`.
Here `Ls(G)` is the maximum number of leaves of a spanning tree, `λ(v)` is the
independence number of the subgraph induced by the neighbourhood of `v`, and `δ(G)` is the
minimum degree.

The factor `⌊1/δ(G)⌋` is `1` when `δ(G) = 1` and `0` otherwise. Proved in [Hu26]; the linked
Lean file proves this statement with the definitions of `Ls` and `indepNeighborsCard` used here.
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://github.com/ihateSAS/wowii162-lean/blob/b0abb4055b3c8d0a2e3419f9957b92810e105ff6/WOWII162.lean#L282"]
theorem conjecture162 (G : SimpleGraph α) [DecidableRel G.Adj] (h : G.Connected) :
    (freqMinIndepNeighbors G : ℝ) * ⌊1 / (G.minDegree : ℝ)⌋ ≤ Ls G := by
  sorry

-- Sanity checks

/-- The frequency of the minimum is at most the number of vertices. -/
@[category test, AMS 5]
example (G : SimpleGraph (Fin 4)) : freqMinIndepNeighbors G ≤ 4 := by
  unfold freqMinIndepNeighbors
  exact (Finset.card_le_univ _).trans (by simp)

/-- The factor `⌊1/δ(G)⌋` is `1` when `δ(G) = 1`. -/
@[category test, AMS 5]
example : ⌊1 / ((1 : ℕ) : ℝ)⌋ = 1 := by norm_num

/-- The factor `⌊1/δ(G)⌋` is `0` when `δ(G) = 2`. -/
@[category test, AMS 5]
example : ⌊1 / ((2 : ℕ) : ℝ)⌋ = 0 := by norm_num [Int.floor_eq_zero_iff]

end WrittenOnTheWallII.GraphConjecture162
