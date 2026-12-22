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
# The Kaneko–Kano–Suzuki conjecture (2003)

Every proper edge-colouring of the complete graph $K_n$ with $n \ge 5$ contains
$\lfloor n/2 \rfloor$ pairwise edge-disjoint rainbow spanning trees.

Kaneko, Kano, and Suzuki proved that three such trees always exist. The bound
$\lfloor n/2 \rfloor$ is best possible by edge counting. The case $n = 4$ fails for the
proper $3$-edge-colouring whose colour classes are the three perfect matchings.
Pokrovskiy and Sudakov proved that a linear number of rainbow spanning trees exists.
The exact conjecture remains open.

*References:*
* A. Kaneko, M. Kano, and K. Suzuki, *Three edge-disjoint multicolored spanning trees in
  complete graphs*, preprint, 2003.
* A. Pokrovskiy and B. Sudakov, *Linearly many rainbow trees in properly edge-coloured
  complete graphs*, J. Combin. Theory Ser. B **132** (2018), 134–156.
  [arXiv:1703.07301](https://arxiv.org/abs/1703.07301)
-/

@[expose] public section

open SimpleGraph

namespace KanekoKanoSuzukiConjecture

/-- A colouring of the edges of $K_n$ is proper if edges that share a vertex receive
different colours. -/
def IsProperCompleteEdgeColoring {n : ℕ} {α : Type*} (c : Sym2 (Fin n) → α) : Prop :=
  ∀ ⦃u v w : Fin n⦄, u ≠ v → u ≠ w → v ≠ w → c s(u, v) ≠ c s(u, w)

/-- A spanning tree is rainbow if its edges all receive different colours. -/
def IsRainbowSpanningTree {n : ℕ} {α : Type*} (c : Sym2 (Fin n) → α)
    (T : SimpleGraph (Fin n)) : Prop :=
  T.IsTree ∧ Set.InjOn c T.edgeSet

/-- There exist `k` pairwise edge-disjoint rainbow spanning trees for the colouring `c`. -/
def HasDisjointRainbowSpanningTrees (n k : ℕ) {α : Type*} (c : Sym2 (Fin n) → α) : Prop :=
  ∃ T : Fin k → SimpleGraph (Fin n),
    (∀ i, IsRainbowSpanningTree c (T i)) ∧
      ∀ i j, i ≠ j → Disjoint (T i) (T j)

/--
**The Kaneko–Kano–Suzuki conjecture (2003).**

For every $n \ge 5$ and every proper edge-colouring of $K_n$, there are $\lfloor n/2 \rfloor$
pairwise edge-disjoint rainbow spanning trees.
-/
@[category research open, AMS 5]
theorem kaneko_kano_suzuki_conjecture {n : ℕ} (hn : 5 ≤ n) {α : Type*}
    (c : Sym2 (Fin n) → α) (hc : IsProperCompleteEdgeColoring c) :
    HasDisjointRainbowSpanningTrees n (n / 2) c := by
  sorry

/-- Under a proper colouring, every star is rainbow. -/
@[category API, AMS 5]
lemma star_injOn_of_proper {n : ℕ} {α : Type*} {c : Sym2 (Fin n) → α}
    (hc : IsProperCompleteEdgeColoring c) (r : Fin n) :
    Set.InjOn c (starGraph r).edgeSet := by
  intro e he f hf hcol
  induction e using Sym2.ind with
  | h a b =>
    induction f using Sym2.ind with
    | h x y =>
      have hab : a ≠ b ∧ (a = r ∨ b = r) := starGraph_adj.mp he
      have hxy : x ≠ y ∧ (x = r ∨ y = r) := starGraph_adj.mp hf
      -- Both edges meet the centre, so a shared colour forces the other endpoints to agree.
      have other_eq : (if a = r then b else a) = (if x = r then y else x) := by
        by_contra hne
        have hca : r ≠ (if a = r then b else a) := by
          split_ifs with ha
          · subst ha; exact hab.1
          · exact (hab.2.resolve_left ha) ▸ hab.1.symm
        have hcx : r ≠ (if x = r then y else x) := by
          split_ifs with hx
          · subst hx; exact hxy.1
          · exact (hxy.2.resolve_left hx) ▸ hxy.1.symm
        have heq : s(a, b) = s(r, if a = r then b else a) := by
          split_ifs with ha
          · subst ha; rfl
          · have : b = r := hab.2.resolve_left ha
            subst this; exact Sym2.eq_swap
        have hfeq : s(x, y) = s(r, if x = r then y else x) := by
          split_ifs with hx
          · subst hx; rfl
          · have : y = r := hxy.2.resolve_left hx
            subst this; exact Sym2.eq_swap
        exact hc hca hcx hne (by simpa [heq, hfeq] using hcol)
      have heq : s(a, b) = s(r, if a = r then b else a) := by
        split_ifs with ha
        · subst ha; rfl
        · have : b = r := hab.2.resolve_left ha
          subst this; exact Sym2.eq_swap
      have hfeq : s(x, y) = s(r, if x = r then y else x) := by
        split_ifs with hx
        · subst hx; rfl
        · have : y = r := hxy.2.resolve_left hx
          subst this; exact Sym2.eq_swap
      simp [heq, hfeq, other_eq]

/-- The star at any vertex is a rainbow spanning tree for a proper colouring. -/
@[category API, AMS 5]
lemma star_isRainbowSpanningTree {n : ℕ} {α : Type*} {c : Sym2 (Fin n) → α}
    (hc : IsProperCompleteEdgeColoring c) (r : Fin n) :
    IsRainbowSpanningTree c (starGraph r) :=
  ⟨isTree_starGraph r, star_injOn_of_proper hc r⟩

@[category API, AMS 5]
lemma fin_div_two_two : 2 / 2 = 1 := rfl

@[category API, AMS 5]
lemma fin_div_three_two : 3 / 2 = 1 := rfl

/-- For $n = 2$, every proper edge-colouring of $K_2$ has one rainbow spanning tree. -/
@[category test, AMS 5]
theorem kaneko_kano_suzuki_two {α : Type*} (c : Sym2 (Fin 2) → α)
    (hc : IsProperCompleteEdgeColoring c) :
    HasDisjointRainbowSpanningTrees 2 (2 / 2) c := by
  rw [fin_div_two_two]
  refine ⟨fun _ => starGraph (0 : Fin 2), fun _ => star_isRainbowSpanningTree hc 0, ?_⟩
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

/-- For $n = 3$, every proper edge-colouring of $K_3$ has one rainbow spanning tree. -/
@[category test, AMS 5]
theorem kaneko_kano_suzuki_three {α : Type*} (c : Sym2 (Fin 3) → α)
    (hc : IsProperCompleteEdgeColoring c) :
    HasDisjointRainbowSpanningTrees 3 (3 / 2) c := by
  rw [fin_div_three_two]
  refine ⟨fun _ => starGraph (0 : Fin 3), fun _ => star_isRainbowSpanningTree hc 0, ?_⟩
  intro i j hij
  exact (hij (Subsingleton.elim i j)).elim

/-- The proper $3$-edge-colouring of $K_4$ whose colour classes are the perfect matchings. -/
def k4Color : Sym2 (Fin 4) → Fin 3 := fun e =>
  if e = s(0, 1) ∨ e = s(2, 3) then 0
  else if e = s(0, 2) ∨ e = s(1, 3) then 1
  else 2

@[category API, AMS 5]
lemma k4Color_proper : IsProperCompleteEdgeColoring k4Color := by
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

@[category API, AMS 5]
lemma edge_not_isDiag {n : ℕ} {T : SimpleGraph (Fin n)} {e : Sym2 (Fin n)}
    (he : e ∈ T.edgeSet) : ¬ e.IsDiag :=
  T.not_isDiag_of_mem_edgeSet he

/-- A rainbow spanning tree for `k4Color` uses exactly one edge of each colour. -/
@[category API, AMS 5]
lemma k4_rainbow_tree_colors {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj]
    (hT : T.IsTree) (hr : Set.InjOn k4Color T.edgeSet) :
    (∃ e ∈ T.edgeSet, k4Color e = 0) ∧
      (∃ e ∈ T.edgeSet, k4Color e = 1) ∧
        (∃ e ∈ T.edgeSet, k4Color e = 2) := by
  have hcard : T.edgeFinset.card = 3 := by
    have := hT.card_edgeFinset
    simp at this
    omega
  have himg : (T.edgeFinset.image k4Color).card = 3 := by
    rw [Finset.card_image_of_injOn]
    · exact hcard
    · intro e he f hf
      exact hr (by simpa using he) (by simpa using hf)
  have huniv : T.edgeFinset.image k4Color = Finset.univ :=
    Finset.eq_univ_of_card _ (by simp [himg])
  have hmem : ∀ col : Fin 3, ∃ e ∈ T.edgeSet, k4Color e = col := by
    intro col
    have : col ∈ T.edgeFinset.image k4Color := by simp [huniv]
    obtain ⟨e, he, hcol⟩ := Finset.mem_image.mp this
    exact ⟨e, by simpa using he, hcol⟩
  exact ⟨hmem 0, hmem 1, hmem 2⟩

@[category API, AMS 5]
lemma edgeSet_eq_triple_of_rainbow {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj]
    (_hT : T.IsTree) (hr : Set.InjOn k4Color T.edgeSet)
    {e0 e1 e2 : Sym2 (Fin 4)}
    (he0 : e0 ∈ T.edgeSet) (he1 : e1 ∈ T.edgeSet) (he2 : e2 ∈ T.edgeSet)
    (hc0 : k4Color e0 = 0) (hc1 : k4Color e1 = 1) (hc2 : k4Color e2 = 2) :
    T.edgeSet = {e0, e1, e2} := by
  ext e
  constructor
  · intro he
    have hcol : k4Color e = 0 ∨ k4Color e = 1 ∨ k4Color e = 2 := by
      generalize h : k4Color e = col
      fin_cases col <;> simp
    rcases hcol with h | h | h
    · exact Or.inl (hr he he0 (h.trans hc0.symm))
    · exact Or.inr <| Or.inl (hr he he1 (h.trans hc1.symm))
    · exact Or.inr <| Or.inr (hr he he2 (h.trans hc2.symm))
  · intro he
    rcases he with rfl | rfl | rfl <;> assumption

@[category API, AMS 5]
lemma not_isTree_of_isolated_four {T : SimpleGraph (Fin 4)} {v : Fin 4}
    (hiso : ∀ w, ¬ T.Adj v w) : ¬ T.IsTree := by
  intro hT
  obtain ⟨w, hw⟩ := hT.connected.preconnected.exists_adj_of_nontrivial v
  exact hiso w hw

@[category API, AMS 5]
lemma eq_of_edgeSet_triple {T : SimpleGraph (Fin 4)} {e0 e1 e2 : Sym2 (Fin 4)}
    (hdiag : ¬ e0.IsDiag ∧ ¬ e1.IsDiag ∧ ¬ e2.IsDiag)
    (h : T.edgeSet = {e0, e1, e2}) :
    T = fromEdgeSet {e0, e1, e2} := by
  apply edgeSet_injective
  rw [h, edgeSet_fromEdgeSet]
  ext e
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.mem_diagSet]
  constructor
  · rintro (rfl | rfl | rfl)
    · exact ⟨Or.inl rfl, hdiag.1⟩
    · exact ⟨Or.inr (Or.inl rfl), hdiag.2.1⟩
    · exact ⟨Or.inr (Or.inr rfl), hdiag.2.2⟩
  · exact fun he => he.1

@[category API, AMS 5]
lemma starGraph_zero_four :
    starGraph (0 : Fin 4) = fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)} := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]

@[category API, AMS 5]
lemma starGraph_one_four :
    starGraph (1 : Fin 4) = fromEdgeSet {s(1, 0), s(1, 3), s(1, 2)} := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]

@[category API, AMS 5]
lemma starGraph_two_four :
    starGraph (2 : Fin 4) = fromEdgeSet {s(2, 3), s(2, 0), s(2, 1)} := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]

@[category API, AMS 5]
lemma starGraph_three_four :
    starGraph (3 : Fin 4) = fromEdgeSet {s(3, 2), s(3, 1), s(3, 0)} := by
  ext u v
  fin_cases u <;> fin_cases v <;> simp [starGraph_adj, fromEdgeSet_adj]

/-- The only rainbow spanning trees for `k4Color` are the four stars. -/
@[category API, AMS 5]
lemma k4_rainbow_tree_eq_star {T : SimpleGraph (Fin 4)} [DecidableRel T.Adj]
    (hT : T.IsTree) (hr : Set.InjOn k4Color T.edgeSet) :
    ∃ r : Fin 4, T = starGraph r := by
  obtain ⟨⟨e0, he0, hc0⟩, ⟨e1, he1, hc1⟩, ⟨e2, he2, hc2⟩⟩ := k4_rainbow_tree_colors hT hr
  have h0 := (k4Color_eq_zero_iff (edge_not_isDiag he0)).1 hc0
  have h1 := (k4Color_eq_one_iff (edge_not_isDiag he1)).1 hc1
  have h2 := (k4Color_eq_two_iff (edge_not_isDiag he2)).1 hc2
  have hedges := edgeSet_eq_triple_of_rainbow hT hr he0 he1 he2 hc0 hc1 hc2
  have hdiag : ¬ e0.IsDiag ∧ ¬ e1.IsDiag ∧ ¬ e2.IsDiag :=
    ⟨edge_not_isDiag he0, edge_not_isDiag he1, edge_not_isDiag he2⟩
  have hgraph : T = fromEdgeSet {e0, e1, e2} := eq_of_edgeSet_triple hdiag hedges
  rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · refine ⟨0, ?_⟩
    rw [hgraph, h0, h1, h2, starGraph_zero_four]
  · refine (not_isTree_of_isolated_four (T := T) (v := 3) ?_ hT).elim
    intro w hw
    have : s(3, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this
  · refine (not_isTree_of_isolated_four (T := T) (v := 2) ?_ hT).elim
    intro w hw
    have : s(2, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this
  · refine ⟨1, ?_⟩
    rw [hgraph, h0, h1, h2, starGraph_one_four]
    congr 1
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h <;> rcases h with h | h | h <;>
      simp_all [Sym2.eq_swap (a := (0 : Fin 4)) (b := 1)]
  · refine (not_isTree_of_isolated_four (T := T) (v := 1) ?_ hT).elim
    intro w hw
    have : s(1, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this
  · refine ⟨2, ?_⟩
    rw [hgraph, h0, h1, h2, starGraph_two_four]
    congr 1
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h <;> rcases h with h | h | h <;>
      simp_all [Sym2.eq_swap (a := (0 : Fin 4)) (b := 2),
        Sym2.eq_swap (a := (1 : Fin 4)) (b := 2)]
  · refine ⟨3, ?_⟩
    rw [hgraph, h0, h1, h2, starGraph_three_four]
    congr 1
    ext e
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    constructor <;> intro h <;> rcases h with h | h | h <;>
      simp_all [Sym2.eq_swap (a := (0 : Fin 4)) (b := 3),
        Sym2.eq_swap (a := (1 : Fin 4)) (b := 3),
        Sym2.eq_swap (a := (2 : Fin 4)) (b := 3)]
  · refine (not_isTree_of_isolated_four (T := T) (v := 0) ?_ hT).elim
    intro w hw
    have : s(0, w) ∈ T.edgeSet := hw
    simp [hedges, h0, h1, h2] at this

/-- Distinct stars on four vertices share an edge. -/
@[category API, AMS 5]
lemma not_disjoint_starGraph_four {r s : Fin 4} (hrs : r ≠ s) :
    ¬ Disjoint (starGraph r) (starGraph s) := by
  intro h
  have hadj : (starGraph r).Adj r s := starGraph_adj.mpr ⟨hrs, Or.inl rfl⟩
  have hadj' : (starGraph s).Adj r s := starGraph_adj.mpr ⟨hrs, Or.inr rfl⟩
  exact (h.le_bot ⟨hadj, hadj'⟩).elim

/-- The matching colouring of $K_4$ has no two edge-disjoint rainbow spanning trees. -/
@[category test, AMS 5]
theorem not_kaneko_kano_suzuki_four :
    IsProperCompleteEdgeColoring k4Color ∧
      ¬ HasDisjointRainbowSpanningTrees 4 2 k4Color := by
  refine ⟨k4Color_proper, ?_⟩
  rintro ⟨T, hT, hdisj⟩
  classical
  obtain ⟨r, hr⟩ := k4_rainbow_tree_eq_star (hT 0).1 (hT 0).2
  obtain ⟨s, hs⟩ := k4_rainbow_tree_eq_star (hT 1).1 (hT 1).2
  have hd : Disjoint (T 0) (T 1) := hdisj 0 1 (by decide)
  rw [hr, hs] at hd
  by_cases hrs : r = s
  · subst hrs
    have hadj : (starGraph r).Adj r (r + 1) := by
      fin_cases r <;> decide
    exact (hd.le_bot ⟨hadj, hadj⟩).elim
  · exact not_disjoint_starGraph_four hrs hd

open scoped Classical in
/-- Any family of pairwise edge-disjoint spanning trees on $n \ge 2$ vertices has size at most
$\lfloor n/2 \rfloor$. -/
@[category test, AMS 5]
theorem card_le_half_of_disjoint_spanning_trees {n k : ℕ} (hn : 2 ≤ n)
    (T : Fin k → SimpleGraph (Fin n)) (hT : ∀ i, (T i).IsTree)
    (hdisj : ∀ i j, i ≠ j → Disjoint (T i) (T j)) :
    k ≤ n / 2 := by
  have hcard : ∀ i, (T i).edgeFinset.card = n - 1 := by
    intro i
    have := (hT i).card_edgeFinset
    simp at this
    omega
  let U := Finset.univ.biUnion fun i : Fin k => (T i).edgeFinset
  have hU : U.card = k * (n - 1) := by
    rw [Finset.card_biUnion]
    · simp [hcard]
    · intro i _ j _ hij
      refine Finset.disjoint_left.2 ?_
      intro e hei hej
      have hi : e ∈ (T i).edgeSet := by simpa using hei
      have hj : e ∈ (T j).edgeSet := by simpa using hej
      exact ((disjoint_edgeSet.2 (hdisj i j hij)).le_bot ⟨hi, hj⟩).elim
  have hsub : U ⊆ (⊤ : SimpleGraph (Fin n)).edgeFinset := by
    intro e he
    obtain ⟨i, _, hi⟩ := Finset.mem_biUnion.mp he
    exact edgeFinset_mono le_top hi
  have htop : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
    simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
  have hle : k * (n - 1) ≤ n.choose 2 := by
    rw [← hU, ← htop]
    exact Finset.card_le_card hsub
  have htwo : 2 * n.choose 2 = n * (n - 1) := by
    have hsum := sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
    have hdeg : ∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n * (n - 1) := by
      simp [complete_graph_degree]
    rw [← htop]
    omega
  have hmul : 2 * k * (n - 1) ≤ n * (n - 1) := by
    calc
      2 * k * (n - 1) = 2 * (k * (n - 1)) := by ring
      _ ≤ 2 * n.choose 2 := Nat.mul_le_mul_left 2 hle
      _ = n * (n - 1) := htwo
  have hpos : 0 < n - 1 := by omega
  have h2k : 2 * k ≤ n :=
    Nat.le_of_mul_le_mul_right (by simpa [mul_assoc] using hmul) hpos
  exact (Nat.le_div_iff_mul_le (by decide : 0 < 2)).2 (by simpa [mul_comm] using h2k)

end KanekoKanoSuzukiConjecture
