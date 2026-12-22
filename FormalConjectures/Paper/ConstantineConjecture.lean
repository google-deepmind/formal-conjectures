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
# Constantine's conjecture (2002)

Every proper edge-colouring of $K_{2n}$ with $2n-1$ colours, for $n \ge 3$, admits a
decomposition into $n$ pairwise isomorphic rainbow spanning trees.

This strengthens the Brualdi–Hollingsworth conjecture by requiring the trees to be isomorphic.
The case $n = 2$ fails for $K_4$. Glock, Kühn, Montgomery, and Osthus proved the conjecture
for all sufficiently large $n$. The statement for every $n \ge 3$ remains open.

*References:*
* G. M. Constantine, *Multicolored parallelisms of isomorphic spanning trees*,
  Discrete Math. Theor. Comput. Sci. **5** (2002), 121–126.
* S. Glock, D. Kühn, R. Montgomery, and D. Osthus, *Decompositions into isomorphic rainbow
  spanning trees*, J. Combin. Theory Ser. B **146** (2021), 439–484.
  [arXiv:1903.04262](https://arxiv.org/abs/1903.04262)
-/

@[expose] public section

open Finset SimpleGraph

namespace ConstantineConjecture

/-- A proper `(2n-1)`-edge-colouring of `K_{2n}`: incident edges receive distinct colours. -/
def IsProperOneFactorization (n : ℕ) (c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1)) : Prop :=
  ∀ ⦃u v w : Fin (2 * n)⦄, u ≠ v → u ≠ w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- A spanning tree is rainbow if its edges all receive different colours. -/
def IsRainbowSpanningTree {n : ℕ} (c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1))
    (T : SimpleGraph (Fin (2 * n))) : Prop :=
  T.IsTree ∧ Set.InjOn c T.edgeSet

/-- `K_{2n}` decomposes into `n` pairwise isomorphic rainbow spanning trees. -/
def HasIsomorphicRainbowTreeDecomp (n : ℕ)
    (c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1)) : Prop :=
  ∃ T : Fin n → SimpleGraph (Fin (2 * n)),
    (∀ i, IsRainbowSpanningTree c (T i)) ∧
      (Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) ∧
        (∀ i j, Nonempty (T i ≃g T j)) ∧
          ∀ e : Sym2 (Fin (2 * n)), ¬ e.IsDiag → ∃ i, e ∈ (T i).edgeSet

/--
**Constantine's conjecture (2002).**

For every $n \ge 3$ and every proper $(2n-1)$-edge-colouring of $K_{2n}$, the edges can be
partitioned into $n$ pairwise isomorphic rainbow spanning trees.
-/
@[category research open, AMS 5]
theorem constantine_conjecture :
    ∀ n : ℕ, 3 ≤ n → ∀ c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1),
      IsProperOneFactorization n c → HasIsomorphicRainbowTreeDecomp n c := by
  sorry

/-- For $n = 1$, the unique colouring of $K_2$ decomposes into one rainbow spanning tree. -/
@[category test, AMS 5]
theorem constantine_one (c : Sym2 (Fin (2 * 1)) → Fin (2 * 1 - 1))
    (_hc : IsProperOneFactorization 1 c) :
    HasIsomorphicRainbowTreeDecomp 1 c := by
  refine ⟨fun _ => starGraph (0 : Fin 2), ?_, ?_, ?_, ?_⟩
  · intro i
    refine ⟨isTree_starGraph 0, ?_⟩
    intro e he f hf _
    induction e using Sym2.ind with
    | h a b =>
      induction f using Sym2.ind with
      | h x y =>
        have hab : a ≠ b ∧ (a = 0 ∨ b = 0) := starGraph_adj.mp he
        have hxy : x ≠ y ∧ (x = 0 ∨ y = 0) := starGraph_adj.mp hf
        fin_cases a <;> fin_cases b <;> fin_cases x <;> fin_cases y <;> simp_all
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro i j
    exact ⟨Iso.refl (G := starGraph (0 : Fin 2))⟩
  · intro e he
    refine ⟨0, ?_⟩
    revert he
    refine Sym2.ind (fun u v he => ?_) e
    fin_cases u <;> fin_cases v <;> simp_all [starGraph_adj, Sym2.mk_isDiag_iff]

/-- The proper $3$-edge-colouring of $K_4$ whose colour classes are the perfect matchings. -/
def k4Color : Sym2 (Fin 4) → Fin 3 := fun e =>
  if e = s(0, 1) ∨ e = s(2, 3) then 0
  else if e = s(0, 2) ∨ e = s(1, 3) then 1
  else 2

@[category API, AMS 5]
lemma k4Color_proper : IsProperOneFactorization 2 k4Color := by
  intro u v w huv huw hvw
  fin_cases u <;> fin_cases v <;> fin_cases w <;> simp_all [k4Color]

@[category API, AMS 5]
lemma k4Color_eq_zero_iff {e : Sym2 (Fin 4)} (he : ¬ e.IsDiag) :
    k4Color e = 0 ↔ e = s(0, 1) ∨ e = s(2, 3) := by
  revert he
  refine Sym2.ind (fun u v he => ?_) e
  fin_cases u <;> fin_cases v <;> simp_all [k4Color, Sym2.mk_isDiag_iff]

@[category API, AMS 5]
lemma k4Color_eq_one_iff {e : Sym2 (Fin 4)} (he : ¬ e.IsDiag) :
    k4Color e = 1 ↔ e = s(0, 2) ∨ e = s(1, 3) := by
  revert he
  refine Sym2.ind (fun u v he => ?_) e
  fin_cases u <;> fin_cases v <;> simp_all [k4Color, Sym2.mk_isDiag_iff]

@[category API, AMS 5]
lemma k4Color_eq_two_iff {e : Sym2 (Fin 4)} (he : ¬ e.IsDiag) :
    k4Color e = 2 ↔ e = s(0, 3) ∨ e = s(1, 2) := by
  revert he
  refine Sym2.ind (fun u v he => ?_) e
  fin_cases u <;> fin_cases v <;> simp_all [k4Color, Sym2.mk_isDiag_iff]

open scoped Classical in
/-- A rainbow spanning tree for the matching colouring of $K_4$ uses one edge of each colour. -/
@[category API, AMS 5]
lemma k4_rainbow_tree_colors {T : SimpleGraph (Fin 4)}
    (hT : IsRainbowSpanningTree (n := 2) k4Color T) :
    (∃ e ∈ T.edgeSet, k4Color e = 0) ∧
      (∃ e ∈ T.edgeSet, k4Color e = 1) ∧
        (∃ e ∈ T.edgeSet, k4Color e = 2) := by
  have hcard : T.edgeFinset.card = 3 := by
    have := hT.1.card_edgeFinset
    simp at this
    omega
  have himg : (T.edgeFinset.image k4Color).card = 3 := by
    rw [card_image_of_injOn]
    · exact hcard
    · intro e he f hf
      exact hT.2 (by simpa using he) (by simpa using hf)
  have huniv : T.edgeFinset.image k4Color = univ :=
    eq_univ_of_card _ (by simp [himg])
  have hmem : ∀ col : Fin 3, ∃ e ∈ T.edgeSet, k4Color e = col := by
    intro col
    have : col ∈ T.edgeFinset.image k4Color := by simp [huniv]
    obtain ⟨e, he, hcol⟩ := mem_image.mp this
    exact ⟨e, by simpa using he, hcol⟩
  exact ⟨hmem 0, hmem 1, hmem 2⟩

@[category API, AMS 5]
lemma not_isTree_of_isolated_four {T : SimpleGraph (Fin 4)} {v : Fin 4}
    (hiso : ∀ w, ¬ T.Adj v w) : ¬ T.IsTree := by
  intro hT
  obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
  exact hiso w hw

open scoped Classical in
/-- The only rainbow spanning trees for the matching colouring of $K_4$ are the four stars. -/
@[category API, AMS 5]
lemma k4_rainbow_tree_eq_star {T : SimpleGraph (Fin 4)}
    (hT : IsRainbowSpanningTree (n := 2) k4Color T) :
    ∃ r : Fin 4, T = starGraph r := by
  obtain ⟨⟨e0, he0, hc0⟩, ⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩ := k4_rainbow_tree_colors hT
  have h0 := (k4Color_eq_zero_iff (T.not_isDiag_of_mem_edgeSet he0)).1 hc0
  have h1 := (k4Color_eq_one_iff (T.not_isDiag_of_mem_edgeSet he1)).1 hc1
  have h2 := (k4Color_eq_two_iff (T.not_isDiag_of_mem_edgeSet he2)).1 hc2
  have hedges : T.edgeSet = {e0, e1, e2} := by
    ext e
    constructor
    · intro he
      have hcol : k4Color e = 0 ∨ k4Color e = 1 ∨ k4Color e = 2 := by
        generalize h : k4Color e = col
        fin_cases col <;> simp
      rcases hcol with h | h | h
      · exact Or.inl (hT.2 he he0 (h.trans hc0.symm))
      · exact Or.inr <| Or.inl (hT.2 he he1 (h.trans hc1.symm))
      · exact Or.inr <| Or.inr (hT.2 he he2 (h.trans hc2.symm))
    · intro he
      rcases he with rfl | rfl | rfl <;> assumption
  have hdiag : ¬ e0.IsDiag ∧ ¬ e1.IsDiag ∧ ¬ e2.IsDiag :=
    ⟨T.not_isDiag_of_mem_edgeSet he0, T.not_isDiag_of_mem_edgeSet he1,
      T.not_isDiag_of_mem_edgeSet he2⟩
  have hgraph : T = fromEdgeSet {e0, e1, e2} := by
    apply edgeSet_injective
    rw [hedges, edgeSet_fromEdgeSet]
    ext e
    simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet]
    constructor
    · rintro (rfl | rfl | rfl)
      · exact ⟨Or.inl rfl, hdiag.1⟩
      · exact ⟨Or.inr (Or.inl rfl), hdiag.2.1⟩
      · exact ⟨Or.inr (Or.inr rfl), hdiag.2.2⟩
    · exact fun he => he.1
  have star0 : starGraph (0 : Fin 4) = fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)} := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]
  have star1 : starGraph (1 : Fin 4) = fromEdgeSet {s(1, 0), s(1, 3), s(1, 2)} := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]
  have star2 : starGraph (2 : Fin 4) = fromEdgeSet {s(2, 3), s(2, 0), s(2, 1)} := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]
  have star3 : starGraph (3 : Fin 4) = fromEdgeSet {s(3, 2), s(3, 1), s(3, 0)} := by
    ext u v; fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine ⟨0, ?_⟩
    rw [hgraph, h0, h1, h2, star0]
  · refine (not_isTree_of_isolated_four (v := 3) ?_ hT.1).elim
    intro w hw
    have : s(3, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this
  · refine (not_isTree_of_isolated_four (v := 2) ?_ hT.1).elim
    intro w hw
    have : s(2, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this
  · refine ⟨1, ?_⟩
    rw [hgraph, h0, h1, h2, star1]
    congr 1
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h <;> rcases h with h | h | h <;>
      simp_all [Sym2.eq_swap (a := (0 : Fin 4)) (b := 1)]
  · refine (not_isTree_of_isolated_four (v := 1) ?_ hT.1).elim
    intro w hw
    have : s(1, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this
  · refine ⟨2, ?_⟩
    rw [hgraph, h0, h1, h2, star2]
    congr 1
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h <;> rcases h with h | h | h <;>
      simp_all [Sym2.eq_swap (a := (0 : Fin 4)) (b := 2),
        Sym2.eq_swap (a := (1 : Fin 4)) (b := 2)]
  · refine ⟨3, ?_⟩
    rw [hgraph, h0, h1, h2, star3]
    congr 1
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h <;> rcases h with h | h | h <;>
      simp_all [Sym2.eq_swap (a := (0 : Fin 4)) (b := 3),
        Sym2.eq_swap (a := (1 : Fin 4)) (b := 3),
        Sym2.eq_swap (a := (2 : Fin 4)) (b := 3)]
  · refine (not_isTree_of_isolated_four (v := 0) ?_ hT.1).elim
    intro w hw
    have : s(0, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this

@[category API, AMS 5]
lemma not_disjoint_starGraph_four {r s : Fin 4} (hrs : r ≠ s) :
    ¬ Disjoint (starGraph r).edgeSet (starGraph s).edgeSet := by
  intro h
  have hadj : s(r, s) ∈ (starGraph r).edgeSet := starGraph_adj.mpr ⟨hrs, Or.inl rfl⟩
  have hadj' : s(r, s) ∈ (starGraph s).edgeSet := starGraph_adj.mpr ⟨hrs, Or.inr rfl⟩
  exact (h.le_bot ⟨hadj, hadj'⟩).elim

/-- For $n = 2$, the matching colouring of $K_4$ has no two edge-disjoint rainbow spanning trees. -/
@[category test, AMS 5]
theorem not_constantine_two :
    IsProperOneFactorization 2 k4Color ∧ ¬ HasIsomorphicRainbowTreeDecomp 2 k4Color := by
  refine ⟨k4Color_proper, ?_⟩
  rintro ⟨T, hT, hdisj, _, _⟩
  obtain ⟨r, hr⟩ := k4_rainbow_tree_eq_star (hT 0)
  obtain ⟨s, hs⟩ := k4_rainbow_tree_eq_star (hT 1)
  have hd : Disjoint (T 0).edgeSet (T 1).edgeSet := hdisj (by decide : (0 : Fin 2) ≠ 1)
  rw [hr, hs] at hd
  by_cases hrs : r = s
  · subst hrs
    have hadj : s(r, r + 1) ∈ (starGraph r).edgeSet := by
      fin_cases r <;> decide
    exact (hd.le_bot ⟨hadj, hadj⟩).elim
  · exact not_disjoint_starGraph_four hrs hd

open scoped Classical in
/-- A rainbow spanning tree on $2n$ vertices has $2n-1$ edges and uses every colour once. -/
@[category test, AMS 5]
theorem rainbow_spanning_tree_card_edges {n : ℕ} (hn : 1 ≤ n)
    (c : Sym2 (Fin (2 * n)) → Fin (2 * n - 1))
    (T : SimpleGraph (Fin (2 * n))) (hT : IsRainbowSpanningTree c T) :
    T.edgeFinset.card = 2 * n - 1 ∧ T.edgeFinset.image c = univ := by
  have hcard : T.edgeFinset.card = 2 * n - 1 := by
    have := hT.1.card_edgeFinset
    simp at this
    omega
  have himg : (T.edgeFinset.image c).card = 2 * n - 1 := by
    rw [card_image_of_injOn]
    · exact hcard
    · intro e he f hf
      exact hT.2 (by simpa using he) (by simpa using hf)
  refine ⟨hcard, eq_univ_of_card _ ?_⟩
  simp [himg]

open scoped Classical in
/-- Any `n` pairwise edge-disjoint spanning trees of `K_{2n}` cover every edge. -/
@[category test, AMS 5]
theorem disjoint_trees_cover_complete {n : ℕ} (hn : 1 ≤ n)
    (T : Fin n → SimpleGraph (Fin (2 * n))) (hT : ∀ i, (T i).IsTree)
    (hdisj : Pairwise fun i j => Disjoint (T i).edgeSet (T j).edgeSet) :
    ∀ e : Sym2 (Fin (2 * n)), ¬ e.IsDiag → ∃ i, e ∈ (T i).edgeSet := by
  have hcard : ∀ i, (T i).edgeFinset.card = 2 * n - 1 := by
    intro i
    have := (hT i).card_edgeFinset
    simp at this
    omega
  let U := univ.biUnion fun i : Fin n => (T i).edgeFinset
  have hU : U.card = n * (2 * n - 1) := by
    rw [card_biUnion]
    · simp [hcard]
    · intro i _ j _ hij
      refine disjoint_left.2 ?_
      intro e hei hej
      exact ((hdisj hij).le_bot ⟨by simpa using hei, by simpa using hej⟩).elim
  have htop : (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card = n * (2 * n - 1) := by
    have hchoose : (2 * n).choose 2 = n * (2 * n - 1) := by
      have htwo : 2 * (2 * n).choose 2 = (2 * n) * (2 * n - 1) := by
        have hsum := sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin (2 * n)))
        have hdeg : ∑ v : Fin (2 * n), (⊤ : SimpleGraph (Fin (2 * n))).degree v =
            (2 * n) * (2 * n - 1) := by
          simp [complete_graph_degree]
        have hcardTop : (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card = (2 * n).choose 2 := by
          simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin (2 * n))
        omega
      have : (2 * n) * (2 * n - 1) = 2 * (n * (2 * n - 1)) := by ring
      omega
    have hcardTop : (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset.card = (2 * n).choose 2 := by
      simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin (2 * n))
    omega
  have hsub : U ⊆ (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact edgeFinset_mono le_top hi
  have hUeq : U = (⊤ : SimpleGraph (Fin (2 * n))).edgeFinset :=
    eq_of_subset_of_card_le hsub (by omega)
  intro e he
  have : e ∈ U := by
    rw [hUeq]
    exact mem_edgeFinset.mpr (by simpa [top_adj] using he)
  obtain ⟨i, _, hi⟩ := mem_biUnion.mp this
  exact ⟨i, by simpa using hi⟩

end ConstantineConjecture
