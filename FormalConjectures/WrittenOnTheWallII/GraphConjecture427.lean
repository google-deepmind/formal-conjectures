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
# Written on the Wall II - Conjecture 427

Conjecture 427 (announced Dec. 8, 2010) in its corrected form states: let `G` be a connected
graph on `n > 3` vertices, `C` the set of cut vertices and `P` the set of pendant vertices. Then
`i(G) ≤ |E(C, V - C)| + FLOOR[(2/3)|E(G[V - N(P)])|]`, where `i(G)` is the independent domination
number and `N(P)` is the set of vertices adjacent to a pendant vertex.

The catalogue first posted the bound without saying what `C` and `P` were. Bhattacharjee gave
counterexamples when `C` is read as the center or as the set of maximum-degree vertices [Bh26].
On Nov. 2, 2026 the catalogue fixed `C` as the cut vertices and `P` as the pendant vertices, and
reopened the conjecture. Bhattacharjee's graphs satisfy the corrected bound.

The corrected conjecture is false [Hu26]. A family `G_d` on `6d` vertices has
`i(G_d) - RHS(G_d) = d - 1 - ⌊2d/3⌋ ≥ 1` for `d ≥ 4`. The smallest member, `G_4`, is a clique on
`a_0, ..., a_3` with a pendant vertex at each `a_i` and a path `a_i - u_i - v_i - c_i - y_i` hanging
from each `a_i`. It has `24` vertices and `i(G_4) = 11`, while the right-hand side is `10`.

*References:*
- [E. DeLaViña, Written on the Wall II, Conjectures of Graffiti.pc](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
- [Bh26] D. Bhattacharjee, [Counterexamples to five conjectures of Graffiti.pc on domination](https://hexagonmath.org/2610.00500v1), Hexagon preprint 2610.00500, 2026.
- [Hu26] D. Huang, [Cliques with hanging paths refute Graffiti.pc Conjecture 427](https://github.com/p-form/wowii427-lean/blob/4aed1c62dbc8240610ab2eedb6caae566ff9713a/wowii427.pdf), 2026.
-/

@[expose] public section

namespace WrittenOnTheWallII.GraphConjecture427

open SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- `v` is a cut vertex of `G`: some two vertices other than `v` are joined only by walks
through `v`. For a connected graph, this says that deleting `v` disconnects `G`. -/
def IsCutVertex (G : SimpleGraph α) (v : α) : Prop :=
  ∃ x y : α, x ≠ v ∧ y ≠ v ∧ ∀ p : G.Walk x y, v ∈ p.support

/-- The set `C` of cut vertices of `G`. -/
noncomputable def cutVertices (G : SimpleGraph α) : Finset α :=
  open scoped Classical in
  Finset.univ.filter (IsCutVertex G)

/-- `N(P)`: the vertices adjacent to a pendant vertex. -/
noncomputable def pendantNeighbors (G : SimpleGraph α) [DecidableRel G.Adj] : Finset α :=
  Finset.univ.filter fun v => ∃ p ∈ pendantVertices G, G.Adj p v

/-- `|E(C, V - C)|`: the number of edges with exactly one end in `C`. Each such edge is counted
once, as the ordered pair that starts in `C`. -/
def crossEdgeCount (G : SimpleGraph α) [DecidableRel G.Adj] (C : Finset α) : ℕ :=
  (Finset.univ.filter fun q : α × α => q.1 ∈ C ∧ q.2 ∉ C ∧ G.Adj q.1 q.2).card

/-- `|E(G[W])|`: the number of edges with both ends in `W`. Each such edge gives two ordered
pairs. -/
def inducedEdgeCount (G : SimpleGraph α) [DecidableRel G.Adj] (W : Finset α) : ℕ :=
  (Finset.univ.filter fun q : α × α => q.1 ∈ W ∧ q.2 ∈ W ∧ G.Adj q.1 q.2).card / 2

set_option linter.style.formal_proof_palomar false in
/--
WOWII [Conjecture 427](https://www.uhd.edu/academics/sciences/mathematics-statistics/wowii/)
(corrected form) is false.

The bound `i(G) ≤ R` is stated as the existence of an independent dominating set with at most
`R` vertices. Natural-number division by `3` is the floor. The linked Lean file refutes this
statement with the `24`-vertex graph `G_4` [Hu26].
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at "https://github.com/p-form/wowii427-lean/blob/4aed1c62dbc8240610ab2eedb6caae566ff9713a/WOWII427.lean#L360"]
theorem conjecture427 :
    ¬ ∀ (β : Type) [Fintype β] [DecidableEq β] (G : SimpleGraph β) [DecidableRel G.Adj],
      G.Connected → 3 < Fintype.card β →
      ∃ D : Finset β, G.IsIndepSet (D : Set β) ∧ G.IsDominating (D : Set β) ∧
        D.card ≤ crossEdgeCount G (cutVertices G) +
          2 * inducedEdgeCount G (Finset.univ \ pendantNeighbors G) / 3 := by
  sorry

-- Sanity checks

/-- The triangle has one edge inside `{0, 1}`. -/
@[category test, AMS 5]
example : inducedEdgeCount (⊤ : SimpleGraph (Fin 3)) {0, 1} = 1 := by decide

/-- In the triangle, two edges leave vertex `0`. -/
@[category test, AMS 5]
example : crossEdgeCount (⊤ : SimpleGraph (Fin 3)) {0} = 2 := by decide

/-- The triangle has no cut vertex. -/
@[category test, AMS 5]
example : ¬ IsCutVertex (⊤ : SimpleGraph (Fin 3)) 0 := by
  rintro ⟨x, y, hx, hy, h⟩
  by_cases hxy : x = y
  · subst hxy
    simpa [eq_comm, hx] using h .nil
  · have := h (.cons (by simpa using hxy) .nil)
    simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
      or_false] at this
    rcases this with rfl | rfl <;> simp_all

end WrittenOnTheWallII.GraphConjecture427
