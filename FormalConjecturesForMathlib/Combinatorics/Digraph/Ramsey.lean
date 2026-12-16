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

public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Data.Finset.Sort

/-!
# Independent sets and transitive tournaments in digraphs: links to Ramsey theory

A *transitive tournament* in a digraph `G` is given here by a list `l` with `l.Nodup` and
`l.Pairwise G.Adj`. A set is *independent* in `G` if it is independent in
`G.toSimpleGraphInclusive`.

## Main definitions and results

* `Digraph.orderColouring G`: for a digraph `G` on a linear order, the colouring of pairs
  `{x, y}` by `0` if neither arc is present, `1` if the arc from `min x y` to `max x y` is
  present, and `2` otherwise.
* `Digraph.isIndepSet_of_orderColouring_eq_zero`: a set whose pairs all have colour `0` is
  independent.
* `Digraph.exists_list_of_orderColouring_eq_one`, `Digraph.exists_list_of_orderColouring_eq_two`:
  a finite set whose pairs all have colour `1` (resp. `2`) is a transitive tournament, in
  increasing (resp. decreasing) order.
* `SimpleGraph.completeGraph_isContained_of_isIndepSet_mk_compl`,
  `SimpleGraph.completeGraph_isContained_of_pairwise`: for a simple graph `C`, an independent
  set of the digraph `⟨Cᶜ.Adj⟩` gives a clique of `C`, and a transitive tournament of a simple
  graph (seen as a digraph) gives a clique.

These give $R(n, m) \le k(n, m) \le R(n, m, m)$, where $k(n, m)$ is the least $N$ such that
every digraph on $N$ vertices has an independent set of size $n$ or a transitive tournament of
size $m$. This was observed by Zach Hunter; see
[erdosproblems.com/112](https://www.erdosproblems.com/112).
-/

@[expose] public section

namespace Digraph

variable {V : Type*} [LinearOrder V] (G : Digraph V)

open scoped Classical in
/-- The colouring of the pairs of a linearly ordered vertex type induced by a digraph `G`:
`{x, y}` has colour `0` if neither arc is present, colour `1` if the arc from `min x y` to
`max x y` is present, and colour `2` otherwise (only the arc from `max x y` to `min x y` is
present). -/
noncomputable def orderColouring : Sym2 V → Fin 3 :=
  Sym2.lift ⟨fun x y ↦ if ¬G.Adj x y ∧ ¬G.Adj y x then 0
    else if G.Adj (min x y) (max x y) then 1 else 2, fun x y ↦ by
      simp only [min_comm y x, max_comm y x, and_comm (a := ¬G.Adj y x)]⟩

open scoped Classical in
theorem orderColouring_mk (x y : V) :
    G.orderColouring s(x, y) = if ¬G.Adj x y ∧ ¬G.Adj y x then 0
      else if G.Adj (min x y) (max x y) then 1 else 2 := rfl

variable {G}

/-- Colour `0` means that neither arc is present. -/
theorem not_adj_of_orderColouring_eq_zero {x y : V} (h : G.orderColouring s(x, y) = 0) :
    ¬G.Adj x y ∧ ¬G.Adj y x := by
  rw [orderColouring_mk] at h
  split_ifs at h with h1 h2
  · exact h1
  · exact absurd h (by decide)
  · exact absurd h (by decide)

/-- Colour `1` means that the arc from `min x y` to `max x y` is present. -/
theorem adj_min_max_of_orderColouring_eq_one {x y : V} (h : G.orderColouring s(x, y) = 1) :
    G.Adj (min x y) (max x y) := by
  rw [orderColouring_mk] at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact h2
  · exact absurd h (by decide)

/-- Colour `2` means that some arc is present, but not the arc from `min x y` to `max x y`. -/
theorem adj_or_adj_of_orderColouring_eq_two {x y : V} (h : G.orderColouring s(x, y) = 2) :
    (G.Adj x y ∨ G.Adj y x) ∧ ¬G.Adj (min x y) (max x y) := by
  rw [orderColouring_mk] at h
  split_ifs at h with h1 h2
  · exact absurd h (by decide)
  · exact absurd h (by decide)
  · exact ⟨by tauto, h2⟩

/-- A set whose pairs all have colour `0` is independent. -/
theorem isIndepSet_of_orderColouring_eq_zero {s : Set V}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.orderColouring s(x, y) = 0) :
    G.toSimpleGraphInclusive.IsIndepSet s := by
  intro x hx y hy hxy
  have hc := not_adj_of_orderColouring_eq_zero (h x hx y hy hxy)
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  tauto

/-- A finite set whose pairs all have colour `1` is a transitive tournament when listed in
increasing order. -/
theorem exists_list_of_orderColouring_eq_one {s : Finset V}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.orderColouring s(x, y) = 1) :
    ∃ l : List V, l.length = s.card ∧ l.Nodup ∧ l.Pairwise G.Adj := by
  refine ⟨s.sort, s.length_sort _, s.sort_nodup _, ?_⟩
  refine (s.sortedLT_sort).pairwise.imp_of_mem fun {a b} ha hb hab ↦ ?_
  have := adj_min_max_of_orderColouring_eq_one
    (h a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb) hab.ne)
  rwa [min_eq_left hab.le, max_eq_right hab.le] at this

/-- A finite set whose pairs all have colour `2` is a transitive tournament when listed in
decreasing order. -/
theorem exists_list_of_orderColouring_eq_two {s : Finset V}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → G.orderColouring s(x, y) = 2) :
    ∃ l : List V, l.length = s.card ∧ l.Nodup ∧ l.Pairwise G.Adj := by
  refine ⟨s.sort.reverse, by rw [List.length_reverse, s.length_sort],
    List.nodup_reverse.mpr (s.sort_nodup _), ?_⟩
  rw [List.pairwise_reverse]
  refine (s.sortedLT_sort).pairwise.imp_of_mem fun {b a} hb ha hba ↦ ?_
  have hc := adj_or_adj_of_orderColouring_eq_two
    (h a ((Finset.mem_sort _).mp ha) b ((Finset.mem_sort _).mp hb) hba.ne')
  rw [min_eq_right hba.le, max_eq_left hba.le] at hc
  exact hc.1.resolve_right hc.2

end Digraph

namespace SimpleGraph

variable {V : Type*} {n : ℕ}

/-- If the finite set `s` is independent in the digraph of non-edges of `C`, then `C` contains a
complete graph on `s.card` vertices. -/
theorem completeGraph_isContained_of_isIndepSet_mk_compl (C : SimpleGraph V) {s : Finset V}
    (hs : s.card = n)
    (hind : (Digraph.mk Cᶜ.Adj).toSimpleGraphInclusive.IsIndepSet (s : Set V)) :
    (completeGraph (Fin n)).IsContained C := by
  rw [isContained_iff_exists_le_comap]
  refine ⟨(s.equivFinOfCardEq hs).symm.toEmbedding.trans (Function.Embedding.subtype _), ?_⟩
  intro i j hij
  set f := (s.equivFinOfCardEq hs).symm with hf
  have hne : (f i : V) ≠ f j := fun h ↦ hij (f.injective (Subtype.ext h))
  have h := hind (f i).2 (f j).2 hne
  change C.Adj (f i) (f j)
  by_contra hC
  exact h ((fromRel_adj _ _ _).2 ⟨hne, Or.inl ((compl_adj _ _ _).2 ⟨hne, hC⟩)⟩)

/-- A duplicate-free list that is pairwise adjacent in `C` gives a complete graph in `C`. -/
theorem completeGraph_isContained_of_pairwise (C : SimpleGraph V) {l : List V}
    (hl : l.length = n) (hnd : l.Nodup) (hpw : l.Pairwise C.Adj) :
    (completeGraph (Fin n)).IsContained C := by
  subst hl
  rw [isContained_iff_exists_le_comap]
  refine ⟨⟨l.get, hnd.injective_get⟩, fun i j hij ↦ ?_⟩
  change C.Adj (l.get i) (l.get j)
  rcases lt_or_gt_of_ne hij.ne with h | h
  · exact hpw.rel_get_of_lt h
  · exact (hpw.rel_get_of_lt h).symm

end SimpleGraph
