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
# The star edge-colouring conjecture for subcubic graphs

A *star edge-colouring* of a graph is a proper edge-colouring with no bichromatic path of length
four (five vertices) and no bichromatic cycle of length four. Equivalently, the union of any two
colour classes is an acyclic graph whose components are stars or paths with at most three edges.
Thus a star edge-colouring of $G$ corresponds to a star vertex-colouring of the line graph of $G$.
The least number of colours in a star edge-colouring of $G$ is the
*star chromatic index* $\chi'_{st}(G)$.

Dvořák, Mohar and Šámal proved that every subcubic graph (maximum degree at most $3$) has star
chromatic index at most $7$, and conjectured that the right bound is $6$. The bound $6$ would be
tight, since the complement of a $6$-cycle is a cubic graph with star chromatic index $6$.

*References:*
* [DMS13] Dvořák, Z., Mohar, B. and Šámal, R. (2013). "Star chromatic index." *J. Graph Theory*
  72(3), pp. 313--326. [arXiv:1011.3376](https://arxiv.org/abs/1011.3376)
* [OPG] *Star chromatic index of cubic graphs*, Open Problem Garden.
  [openproblemgarden.org](https://openproblemgarden.org/op/star_chromatic_index_of_cubic_graphs)
* [CG19] Casselgren, C. J. and Granholm, J. B. (2019). "On star edge colorings of bipartite and
  subcubic graphs." [arXiv:1912.02467](https://arxiv.org/abs/1912.02467)
-/

@[expose] public section

open SimpleGraph

namespace StarEdgeColoringConjecture

/-- The set of colours assigned by `c` to the edges of the walk `p`. -/
def walkColors {V : Type*} [DecidableEq V] {G : SimpleGraph V} {k : ℕ} (c : G.edgeSet → Fin k)
    {a b : V} (p : G.Walk a b) : Finset (Fin k) :=
  p.edges.toFinset.attach.image fun e =>
    c ⟨e.1, p.edges_subset_edgeSet (List.mem_toFinset.mp e.2)⟩

/--
`c` is a **star edge-colouring** of `G`: it is a proper edge-colouring, no path with four
edges (five vertices) is bichromatic, and no cycle of length four is bichromatic.
-/
def IsStarEdgeColoring {V : Type*} [DecidableEq V] (G : SimpleGraph V) {k : ℕ}
    (c : G.edgeSet → Fin k) : Prop :=
  G.IsProperEdgeColoring c ∧
  (∀ ⦃a b : V⦄ (p : G.Walk a b), p.IsPath → p.length = 4 → 3 ≤ (walkColors c p).card) ∧
  (∀ ⦃a : V⦄ (p : G.Walk a a), p.IsCycle → p.length = 4 → 3 ≤ (walkColors c p).card)

/-- `G` has a star edge-colouring with `k` colours. -/
def StarEdgeColorable {V : Type*} [DecidableEq V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ c : G.edgeSet → Fin k, IsStarEdgeColoring G c

/--
**The star edge-colouring conjecture for subcubic graphs (Dvořák, Mohar and Šámal [DMS13]).**

Every finite simple graph with maximum degree at most $3$ has a star edge-colouring with at most
$6$ colours.
-/
@[category research open, AMS 5]
theorem star_edge_coloring_subcubic_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 3 → StarEdgeColorable G 6 := by
  sorry

/--
**Dvořák–Mohar–Šámal (2013): every subcubic graph has a star edge-colouring with at most
$7$ colours.**

*Reference:* [DMS13] ([arXiv:1011.3376](https://arxiv.org/abs/1011.3376)).
-/
@[category research solved, AMS 5]
theorem star_edge_coloring_subcubic_conjecture.variants.seven :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.maxDegree ≤ 3 → StarEdgeColorable G 7 := by
  sorry

/-- Colouring the edgeless graph with one colour is a star edge-colouring. -/
@[category test, AMS 5]
theorem bot_starEdgeColorable_one (n : ℕ) : StarEdgeColorable (⊥ : SimpleGraph (Fin n)) 1 := by
  refine ⟨fun _ => 0, ⟨fun e _ _ _ _ => ?_, ?_, ?_⟩⟩
  · have he := e.2
    revert he
    induction e.1 using Sym2.ind with
    | _ x y => simp
  · intro a b p _ _
    exact (p.adj_getVert_succ (i := 0) (by omega)).elim
  · intro a p _ _
    exact (p.adj_getVert_succ (i := 0) (by omega)).elim

/-- Giving every edge its own colour is a star edge-colouring, since a path with four edges and
a cycle of length four each have at least three edges, which then receive distinct colours. -/
@[category test, AMS 5]
theorem starEdgeColorable_card_edgeSet {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [Fintype G.edgeSet] : StarEdgeColorable G (Fintype.card G.edgeSet) := by
  let e := Fintype.equivFin G.edgeSet
  have hinj : Function.Injective (fun x : G.edgeSet => e x) := e.injective
  have hcard : ∀ {a b : V} (p : G.Walk a b), p.edges.Nodup →
      (walkColors (fun x => e x) p).card = p.length := by
    intro a b p hnodup
    unfold walkColors
    rw [Finset.card_image_of_injective]
    · rw [Finset.card_attach, List.toFinset_card_of_nodup hnodup, Walk.length_edges]
    · intro x y hxy
      have h := hinj hxy
      exact Subtype.ext (congrArg (fun z : G.edgeSet => (z : Sym2 V)) h)
  refine ⟨fun x => e x, ⟨G.isProperEdgeColoring_of_injective hinj, ?_, ?_⟩⟩
  · intro a b p hp hl
    rw [hcard p hp.edges_nodup, hl]
    omega
  · intro a p hp hl
    rw [hcard p hp.isCircuit.isTrail.edges_nodup, hl]
    omega

end StarEdgeColoringConjecture
