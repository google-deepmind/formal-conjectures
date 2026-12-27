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
# Hoffman–Singleton packing

The Hoffman–Singleton graph is the unique $7$-regular graph of order $50$ and girth $5$.
It has $175$ edges, and $K_{50}$ has $1225 = 7 \cdot 175$ edges. Rosa asked whether the
edges of $K_{50}$ can be partitioned into seven copies of the Hoffman–Singleton graph.

Šiagiová and Meszka packed five edge-disjoint copies into $K_{50}$. Mačaj later packed six
copies and showed that any seven-copy decomposition has trivial colour-preserving
automorphism group. MathWorld still records the seven-copy decomposition as unsolved.

The graph is defined by Robertson's pentagon–pentagram construction: five pentagons $P_j$,
five pentagrams $Q_k$ (joining every second vertex), with vertex $i$ of $P_j$ adjacent to
vertex $i + jk \pmod 5$ of $Q_k$.

*References:*
- [West, Hoffman–Singleton Decomposition of $K_{50}$](https://dwest.web.illinois.edu/openp/hoffsing.html)
- [MathWorld, Hoffman–Singleton Graph](https://mathworld.wolfram.com/Hoffman-SingletonGraph.html)
- [Šiagiová–Meszka, J. Combin. Des. 11 (2003)](https://doi.org/10.1002/jcd.10049)
- [Mačaj, packings of the Hoffman–Singleton graph, 2018](https://www.iti.zcu.cz/wl2018/pdf/wl2018_macaj.pdf)
- [Robertson, Graphs minimal under girth, valency, and connectivity constraints, 1969]
-/

@[expose] public section

namespace HoffmanSingletonPacking

open Finset SimpleGraph

/-- Vertices of Robertson's construction. The first coordinate is the side: `0` for the
pentagons $P_j$ and `1` for the pentagrams $Q_k$. The second coordinate is the cycle index
and the third is the position on that cycle. -/
abbrev HSVertex := Fin 2 × Fin 5 × Fin 5

/-- Adjacency in Robertson's pentagon–pentagram construction. Two $P$-vertices are adjacent
when they lie on the same pentagon $P_j$ and occupy consecutive positions (step $±1$).
Two $Q$-vertices are adjacent when they lie on the same pentagram $Q_k$ and occupy
positions two apart (step $±2$). A $P$-vertex $(0,j,i)$ is adjacent to the $Q$-vertex
$(1,k,i + jk)$. -/
def hsAdj (u v : HSVertex) : Prop :=
  (u.1 = 0 ∧ v.1 = 0 ∧ u.2.1 = v.2.1 ∧ (v.2.2 = u.2.2 + 1 ∨ u.2.2 = v.2.2 + 1)) ∨
    (u.1 = 1 ∧ v.1 = 1 ∧ u.2.1 = v.2.1 ∧ (v.2.2 = u.2.2 + 2 ∨ u.2.2 = v.2.2 + 2)) ∨
    (u.1 = 0 ∧ v.1 = 1 ∧ v.2.2 = u.2.2 + u.2.1 * v.2.1) ∨
    (v.1 = 0 ∧ u.1 = 1 ∧ u.2.2 = v.2.2 + v.2.1 * u.2.1)

instance : DecidableRel hsAdj := fun _ _ => inferInstanceAs (Decidable (_ ∨ _ ∨ _ ∨ _))

/-- The Hoffman–Singleton graph, via Robertson's pentagon–pentagram construction. -/
def hoffmanSingleton : SimpleGraph HSVertex :=
  .fromRel hsAdj

instance : DecidableRel hoffmanSingleton.Adj :=
  inferInstanceAs (DecidableRel (SimpleGraph.fromRel hsAdj).Adj)

/-- Neighbours of the $P$-vertex $(0,j,i)$. -/
def pNeighbors (j i : Fin 5) : Finset HSVertex :=
  {(0, j, i + 1), (0, j, i - 1)} ∪ univ.image fun k : Fin 5 => ((1, k, i + j * k) : HSVertex)

/-- Neighbours of the $Q$-vertex $(1,k,m)$: the two vertices at step $±2$ on its
pentagram $Q_k$, and one vertex on each pentagon $P_j$. -/
def qNeighbors (k m : Fin 5) : Finset HSVertex :=
  {(1, k, m + 2), (1, k, m - 2)} ∪ univ.image fun j : Fin 5 => ((0, j, m - j * k) : HSVertex)

/-- An edge decomposition of $K_{50}$ into seven copies of the Hoffman–Singleton graph:
seven permutations of the vertices produce pairwise edge-disjoint spanning copies whose
union is the complete graph. -/
def IsHoffmanSingletonDecomposition : Prop :=
  ∃ f : Fin 7 → HSVertex ≃ HSVertex,
    Pairwise (fun a b =>
      Disjoint (hoffmanSingleton.map (f a).toEmbedding).edgeSet
        (hoffmanSingleton.map (f b).toEmbedding).edgeSet) ∧
    ⨆ a, hoffmanSingleton.map (f a).toEmbedding = (⊤ : SimpleGraph HSVertex)

/- ### Sanity checks -/

/-- Robertson's construction has $50$ vertices. -/
@[category API, AMS 5]
theorem card_hsVertex : Fintype.card HSVertex = 50 := by
  simp [HSVertex]

@[category API, AMS 5]
private lemma add_one_ne_self (i : Fin 5) : i + 1 ≠ i := by
  intro h
  have : (1 : Fin 5) = 0 := by
    simpa using congrArg (· - i) h
  exact absurd this (by decide)

@[category API, AMS 5]
private lemma add_two_ne_self (i : Fin 5) : i + 2 ≠ i := by
  intro h
  have : (2 : Fin 5) = 0 := by
    simpa using congrArg (· - i) h
  exact absurd this (by decide)

@[category API, AMS 5]
private lemma add_one_ne_sub_one (i : Fin 5) : i + 1 ≠ i - 1 := by
  have : ∀ i : Fin 5, i + 1 ≠ i - 1 := by decide
  exact this i

@[category API, AMS 5]
private lemma add_two_ne_sub_two (i : Fin 5) : i + 2 ≠ i - 2 := by
  have : ∀ i : Fin 5, i + 2 ≠ i - 2 := by decide
  exact this i

@[category API, AMS 5]
private lemma hsAdj_irrefl (u : HSVertex) : ¬ hsAdj u u := by
  intro h
  rcases h with h | h | h | h
  · rcases h.2.2.2 with h1 | h1
    · exact add_one_ne_self u.2.2 h1.symm
    · exact add_one_ne_self u.2.2 h1.symm
  · rcases h.2.2.2 with h1 | h1
    · exact add_two_ne_self u.2.2 h1.symm
    · exact add_two_ne_self u.2.2 h1.symm
  · exact absurd (h.1.symm.trans h.2.1) (by decide)
  · exact absurd (h.1.symm.trans h.2.1) (by decide)

@[category API, AMS 5]
private lemma hsAdj_symm {u v : HSVertex} (h : hsAdj u v) : hsAdj v u := by
  rcases h with h | h | h | h
  · exact Or.inl ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩
  · exact Or.inr (Or.inl ⟨h.2.1, h.1, h.2.2.1.symm, h.2.2.2.symm⟩)
  · exact Or.inr (Or.inr (Or.inr ⟨h.1, h.2.1, h.2.2⟩))
  · exact Or.inr (Or.inr (Or.inl ⟨h.1, h.2.1, h.2.2⟩))

/-- `fromRel` does not change Robertson's adjacency relation. -/
@[category API, AMS 5]
theorem hoffmanSingleton_adj (u v : HSVertex) : hoffmanSingleton.Adj u v ↔ hsAdj u v := by
  constructor
  · intro h
    rcases h.2 with h | h
    · exact h
    · exact hsAdj_symm h
  · intro h
    exact ⟨fun huv => hsAdj_irrefl u (huv ▸ h), Or.inl h⟩

@[category API, AMS 5]
private lemma adj_p_iff (j i : Fin 5) (v : HSVertex) :
    hsAdj (0, j, i) v ↔ v ∈ pNeighbors j i := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · have hv0 : v.1 = 0 := h.2.1
      have hcycle : v.2.1 = j := h.2.2.1.symm
      rcases h.2.2.2 with hpos | hpos
      · refine mem_union_left _ ?_
        simp only [mem_insert, mem_singleton]
        left
        ext <;> simp [hv0, hcycle, hpos]
      · refine mem_union_left _ ?_
        simp only [mem_insert, mem_singleton]
        right
        have hv : v = ((0, j, i - 1) : HSVertex) := by
          refine Prod.ext hv0 (Prod.ext hcycle ?_)
          calc
            v.2.2 = v.2.2 + 1 - 1 := by simp
            _ = i - 1 := by rw [← hpos]
        simp [hv]
    · exact absurd h.1 (by decide +revert)
    · refine mem_union_right _ ?_
      refine mem_image.2 ⟨v.2.1, mem_univ _, ?_⟩
      refine Prod.ext h.2.1.symm (Prod.ext rfl ?_)
      simp [h.2.2]
    · exact absurd (show (0 : Fin 2) = 1 from h.2.1) (by decide)
  · intro hv
    simp only [pNeighbors, mem_union, mem_insert, mem_singleton, mem_image, mem_univ,
      true_and] at hv
    rcases hv with (rfl | rfl) | ⟨k, rfl⟩
    · exact Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩
    · refine Or.inl ⟨rfl, rfl, rfl, Or.inr ?_⟩
      simp [sub_eq_add_neg, add_assoc]
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl, rfl⟩))

@[category API, AMS 5]
private lemma adj_q_iff (k m : Fin 5) (v : HSVertex) :
    hsAdj (1, k, m) v ↔ v ∈ qNeighbors k m := by
  constructor
  · intro h
    rcases h with h | h | h | h
    · exact absurd h.1 (by decide +revert)
    · have hv1 : v.1 = 1 := h.2.1
      have hcycle : v.2.1 = k := h.2.2.1.symm
      rcases h.2.2.2 with hpos | hpos
      · refine mem_union_left _ ?_
        simp only [mem_insert, mem_singleton]
        left
        ext <;> simp [hv1, hcycle, hpos]
      · refine mem_union_left _ ?_
        simp only [mem_insert, mem_singleton]
        right
        have hv : v = ((1, k, m - 2) : HSVertex) := by
          refine Prod.ext hv1 (Prod.ext hcycle ?_)
          calc
            v.2.2 = v.2.2 + 2 - 2 := by simp
            _ = m - 2 := by rw [← hpos]
        simp [hv]
    · exact absurd (show (1 : Fin 2) = 0 from h.1) (by decide)
    · refine mem_union_right _ ?_
      refine mem_image.2 ⟨v.2.1, mem_univ _, ?_⟩
      have hpos : m = v.2.2 + v.2.1 * k := h.2.2
      refine Prod.ext h.1.symm (Prod.ext rfl ?_)
      simp [hpos]
  · intro hv
    simp only [qNeighbors, mem_union, mem_insert, mem_singleton, mem_image, mem_univ,
      true_and] at hv
    rcases hv with (rfl | rfl) | ⟨j, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inl rfl⟩)
    · refine Or.inr (Or.inl ⟨rfl, rfl, rfl, Or.inr ?_⟩)
      simp [sub_eq_add_neg, add_assoc]
    · refine Or.inr (Or.inr (Or.inr ⟨rfl, rfl, ?_⟩))
      simp [sub_add_cancel]

@[category API, AMS 5]
private lemma pNeighbors_card (j i : Fin 5) : (pNeighbors j i).card = 7 := by
  have hdisj :
      Disjoint ({(0, j, i + 1), (0, j, i - 1)} : Finset HSVertex)
        (univ.image fun k : Fin 5 => ((1, k, i + j * k) : HSVertex)) := by
    refine disjoint_left.2 ?_
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx
    obtain ⟨k, -, rfl⟩ := mem_image.1 hx'
    rcases hx with h | h <;> cases h
  have htwo : ({(0, j, i + 1), (0, j, i - 1)} : Finset HSVertex).card = 2 := by
    refine card_pair ?_
    intro h
    exact add_one_ne_sub_one i (congrArg (fun x : HSVertex => x.2.2) h)
  have himage :
      (univ.image fun k : Fin 5 => ((1, k, i + j * k) : HSVertex)).card = 5 := by
    rw [card_image_of_injective]
    · simp
    · intro a b h
      exact congrArg (fun x : HSVertex => x.2.1) h
  rw [pNeighbors, card_union_of_disjoint hdisj, htwo, himage]

@[category API, AMS 5]
private lemma qNeighbors_card (k m : Fin 5) : (qNeighbors k m).card = 7 := by
  have hdisj :
      Disjoint ({(1, k, m + 2), (1, k, m - 2)} : Finset HSVertex)
        (univ.image fun j : Fin 5 => ((0, j, m - j * k) : HSVertex)) := by
    refine disjoint_left.2 ?_
    intro x hx hx'
    simp only [mem_insert, mem_singleton] at hx
    obtain ⟨j, -, rfl⟩ := mem_image.1 hx'
    rcases hx with h | h <;> cases h
  have htwo : ({(1, k, m + 2), (1, k, m - 2)} : Finset HSVertex).card = 2 := by
    refine card_pair ?_
    intro h
    exact add_two_ne_sub_two m (congrArg (fun x : HSVertex => x.2.2) h)
  have himage :
      (univ.image fun j : Fin 5 => ((0, j, m - j * k) : HSVertex)).card = 5 := by
    rw [card_image_of_injective]
    · simp
    · intro a b h
      exact congrArg (fun x : HSVertex => x.2.1) h
  rw [qNeighbors, card_union_of_disjoint hdisj, htwo, himage]

/-- Every vertex of the Hoffman–Singleton graph has degree $7$. -/
@[category API, AMS 5]
theorem hoffmanSingleton_degree (v : HSVertex) : hoffmanSingleton.degree v = 7 := by
  obtain ⟨s, j, i⟩ := v
  by_cases hs : s = 0
  · subst hs
    have hset : hoffmanSingleton.neighborFinset (0, j, i) = pNeighbors j i := by
      ext w
      simp [hoffmanSingleton_adj, adj_p_iff]
    rw [degree, hset, pNeighbors_card]
  · have hs1 : s = 1 := Fin.eq_one_of_ne_zero _ hs
    subst hs1
    have hset : hoffmanSingleton.neighborFinset (1, j, i) = qNeighbors j i := by
      ext w
      simp [hoffmanSingleton_adj, adj_q_iff]
    rw [degree, hset, qNeighbors_card]

/-- The Hoffman–Singleton graph has $175$ edges. -/
@[category API, AMS 5]
theorem card_edgeFinset_hoffmanSingleton : hoffmanSingleton.edgeFinset.card = 175 := by
  have hsum := hoffmanSingleton.sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : HSVertex, hoffmanSingleton.degree v = 350 := by
    simp [hoffmanSingleton_degree]
  rw [hdeg] at hsum
  omega

/-- The complete graph on the Hoffman–Singleton vertices has $1225$ edges. -/
@[category API, AMS 5]
theorem card_edgeFinset_complete_hsVertex :
    (⊤ : SimpleGraph HSVertex).edgeFinset.card = 1225 := by
  rw [card_edgeFinset_top_eq_card_choose_two, card_hsVertex]
  decide

/-- Seven copies of the Hoffman–Singleton graph use exactly the edges of $K_{50}$. -/
@[category API, AMS 5]
theorem seven_mul_hoffmanSingleton_edges : 7 * 175 = 1225 := by
  decide

/--
**Hoffman–Singleton packing.**

Does $K_{50}$ decompose into seven edge-disjoint copies of the Hoffman–Singleton graph?
-/
@[category research open, question, AMS 5]
theorem hoffman_singleton_packing : IsHoffmanSingletonDecomposition := by
  sorry

end HoffmanSingletonPacking
