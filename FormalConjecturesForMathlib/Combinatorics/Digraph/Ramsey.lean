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

* `Digraph.exists_isIndepSet_of_sq_le_card`: in a digraph with no transitive triple, every
  finite vertex set with at least `n ^ 2` elements contains an independent set of size `n`.
* `Digraph.exists_isIndepSet_or_exists_list_of_sq_le_card`: the same for any digraph, with the
  alternative that the digraph has a transitive tournament of size `3`.

The first four give $R(n, m) \le k(n, m) \le R(n, m, m)$, where $k(n, m)$ is the least $N$ such
that every digraph on $N$ vertices has an independent set of size $n$ or a transitive tournament
of size $m$. This was observed by Zach Hunter; see
[erdosproblems.com/112](https://www.erdosproblems.com/112).

The last two give $k(n, 3) \le n^2$, a theorem of Larson and Mitchell [LaMi97]. The proof here
is the short induction of [IRW21] (Corollary 2.2 and Lemma 2.3).

## References

* [LaMi97] Larson, Jean A. and Mitchell, William J., *On a problem of Erdős and Rado*. Ann.
  Comb. (1997), 245-252.
* [IRW21] Ihringer, F., Rajendraprasad, D. and Weinert, T., *New bounds on the Ramsey number
  $r(I_m,L_n)$*. Discrete Math. 344 (2021), 112268. [arXiv:1707.09556](https://arxiv.org/abs/1707.09556)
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

namespace Digraph

variable {V : Type*} {G : Digraph V}

/-- If `G` has no transitive triple, then a set of out-neighbours of `v`, none equal to `v`, is
independent: an arc inside it would form a transitive triple with `v` as its source. -/
theorem isIndepSet_of_forall_adj_left
    (hG : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj a c → ¬G.Adj b c) {v : V}
    {s : Set V} (hs : ∀ u ∈ s, u ≠ v ∧ G.Adj v u) : G.toSimpleGraphInclusive.IsIndepSet s := by
  intro a ha b hb hab
  obtain ⟨hav, hva⟩ := hs a ha
  obtain ⟨hbv, hvb⟩ := hs b hb
  rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · exact hG v a b hav.symm hbv.symm hab hva hvb h
  · exact hG v b a hbv.symm hav.symm hab.symm hvb hva h

/-- If `G` has no transitive triple, then a set of in-neighbours of `v`, none equal to `v`, is
independent: an arc inside it would form a transitive triple with `v` as its sink. -/
theorem isIndepSet_of_forall_adj_right
    (hG : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj a c → ¬G.Adj b c) {v : V}
    {s : Set V} (hs : ∀ u ∈ s, u ≠ v ∧ G.Adj u v) : G.toSimpleGraphInclusive.IsIndepSet s := by
  intro a ha b hb hab
  obtain ⟨hav, hav'⟩ := hs a ha
  obtain ⟨hbv, hbv'⟩ := hs b hb
  rw [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  rintro ⟨-, h | h⟩
  · exact hG a b v hab hav hbv h hav' hbv'
  · exact hG b a v hab.symm hbv hav h hbv' hav'

/-- Adding to an independent set a vertex with no arc to or from it gives an independent set. -/
theorem isIndepSet_insert {v : V} {s : Set V} (hs : G.toSimpleGraphInclusive.IsIndepSet s)
    (hv : ∀ u ∈ s, ¬G.Adj v u ∧ ¬G.Adj u v) :
    G.toSimpleGraphInclusive.IsIndepSet (insert v s) := by
  refine Set.Pairwise.insert hs fun b hb _ ↦ ?_
  have := hv b hb
  simp only [toSimpleGraphInclusive, SimpleGraph.fromRel_adj]
  tauto

/-- **Larson–Mitchell** [LaMi97], with the proof of [IRW21] (Corollary 2.2 and Lemma 2.3). If
the digraph `G` has no transitive triple, then every finite set `S` of vertices with
`n ^ 2 ≤ S.card` contains an independent set of size `n`.

The proof is by induction on `n`. Pick `v ∈ S`. The out-neighbours of `v` in `S` are independent,
and so are its in-neighbours. If neither set has `n + 1` elements, then at least `n ^ 2` vertices
of `S` have no arc to or from `v`. Apply the induction hypothesis to them and add `v`. -/
theorem exists_isIndepSet_of_sq_le_card
    (hG : ∀ a b c, a ≠ b → a ≠ c → b ≠ c → G.Adj a b → G.Adj a c → ¬G.Adj b c) (n : ℕ)
    (S : Finset V) (hS : n ^ 2 ≤ S.card) :
    ∃ s : Finset V, s ⊆ S ∧ s.card = n ∧ G.toSimpleGraphInclusive.IsIndepSet (s : Set V) := by
  classical
  induction n generalizing S with
  | zero => exact ⟨∅, by simp, by simp, by simp⟩
  | succ n ih =>
    obtain ⟨v, hv⟩ : S.Nonempty := Finset.card_pos.mp (lt_of_lt_of_le (by simp) hS)
    by_cases hp : n + 1 ≤ (S.filter fun u ↦ u ≠ v ∧ G.Adj v u).card
    · obtain ⟨s, hsP, hsc⟩ := Finset.exists_subset_card_eq hp
      exact ⟨s, hsP.trans (Finset.filter_subset _ _), hsc,
        isIndepSet_of_forall_adj_left hG fun u hu ↦ (Finset.mem_filter.mp (hsP hu)).2⟩
    by_cases hq : n + 1 ≤ (S.filter fun u ↦ u ≠ v ∧ G.Adj u v).card
    · obtain ⟨s, hsQ, hsc⟩ := Finset.exists_subset_card_eq hq
      exact ⟨s, hsQ.trans (Finset.filter_subset _ _), hsc,
        isIndepSet_of_forall_adj_right hG fun u hu ↦ (Finset.mem_filter.mp (hsQ hu)).2⟩
    have hsub : S ⊆ insert v ((S.filter fun u ↦ u ≠ v ∧ G.Adj v u) ∪
        (S.filter fun u ↦ u ≠ v ∧ G.Adj u v) ∪
        (S.filter fun u ↦ u ≠ v ∧ ¬G.Adj v u ∧ ¬G.Adj u v)) := by
      intro u hu
      simp only [Finset.mem_insert, Finset.mem_union, Finset.mem_filter]
      tauto
    have h1 := (Finset.card_le_card hsub).trans (Finset.card_insert_le _ _)
    have h2 := Finset.card_union_le ((S.filter fun u ↦ u ≠ v ∧ G.Adj v u) ∪
      (S.filter fun u ↦ u ≠ v ∧ G.Adj u v)) (S.filter fun u ↦ u ≠ v ∧ ¬G.Adj v u ∧ ¬G.Adj u v)
    have h3 := Finset.card_union_le (S.filter fun u ↦ u ≠ v ∧ G.Adj v u)
      (S.filter fun u ↦ u ≠ v ∧ G.Adj u v)
    have h4 : (n + 1) ^ 2 = n ^ 2 + 2 * n + 1 := by rw [add_sq, mul_one, one_pow]
    obtain ⟨I, hIT, hIc, hI⟩ := ih (S.filter fun u ↦ u ≠ v ∧ ¬G.Adj v u ∧ ¬G.Adj u v) (by omega)
    have hvI : v ∉ I := fun h ↦ (Finset.mem_filter.mp (hIT h)).2.1 rfl
    refine ⟨insert v I, Finset.insert_subset hv (hIT.trans (Finset.filter_subset _ _)), ?_, ?_⟩
    · rw [Finset.card_insert_of_notMem hvI, hIc]
    · rw [Finset.coe_insert]
      exact isIndepSet_insert hI fun u hu ↦ (Finset.mem_filter.mp (hIT hu)).2.2

/-- **Larson–Mitchell** [LaMi97], see also [IRW21]. For any digraph `G` and any finite set `S` of
vertices with `n ^ 2 ≤ S.card`, either `S` contains an independent set of size `n`, or `G` has a
transitive tournament of size `3`. -/
theorem exists_isIndepSet_or_exists_list_of_sq_le_card (G : Digraph V) (n : ℕ) (S : Finset V)
    (hS : n ^ 2 ≤ S.card) :
    (∃ s : Finset V, s ⊆ S ∧ s.card = n ∧ G.toSimpleGraphInclusive.IsIndepSet (s : Set V)) ∨
      ∃ l : List V, l.length = 3 ∧ l.Nodup ∧ l.Pairwise G.Adj := by
  by_cases h : ∃ l : List V, l.length = 3 ∧ l.Nodup ∧ l.Pairwise G.Adj
  · exact .inr h
  · exact .inl (exists_isIndepSet_of_sq_le_card (fun a b c hab hac hbc h1 h2 h3 ↦
      h ⟨[a, b, c], rfl, by simp [*], by simp [*]⟩) n S hS)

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
