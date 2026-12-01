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
# Erdős Problem 23

*References:*
* [erdosproblems.com/23](https://www.erdosproblems.com/23)
* [OEIS A389646](https://oeis.org/A389646)
* [Balogh-Clemen-Lidicky, Max Cuts in Triangle-free Graphs](https://arxiv.org/abs/2103.14179)
* [McKay, Extremal graphs for bipartization of triangle-free graphs](https://users.cecs.anu.edu.au/~bdm/data/graphs.html)
-/

@[expose] public section

open SimpleGraph BigOperators

namespace Erdos23

open scoped Classical in
/--
Every triangle-free graph on $5$ vertices can be made bipartite by removing at most $1$ edge.
This is the $n = 1$ case of Erdős Problem 23.
-/
@[category test, AMS 5]
theorem erdos_23.variants.n1 :
    ∀ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 5)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 1 := by
  intro G hcf
  have htri : ∀ x y z : Fin 5, G.Adj x y → G.Adj y z → ¬ G.Adj x z := by
    intro x y z hxy hyz hxz
    refine hcf {x, y, z} ⟨?_, ?_⟩
    · intro a ha b hb hab
      simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
        Set.mem_singleton_iff] at ha hb
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        simp_all [SimpleGraph.adj_comm]
    · rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [G.ne_of_adj hyz]
      · simp [G.ne_of_adj hxy, G.ne_of_adj hxz]
  -- Helper: on any vertex set `S`, if `u ∈ S` has `≥ S.card - 2` neighbors in `S`, `S` is 2-colorable.
  have hbip_of_deg : ∀ (S : Finset (Fin 5)) (u : Fin 5), u ∈ S →
      S.card ≤ (S.filter (G.Adj u)).card + 2 →
      ∃ c : Fin 5 → Fin 2, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
    intro S u hu hcard
    refine ⟨fun w => if G.Adj u w then 1 else 0, fun x hx y hy hxy hcol => ?_⟩
    by_cases hux : G.Adj u x <;> by_cases huy : G.Adj u y
    · exact htri u x y hux hxy huy
    · simp [hux, huy] at hcol
    · simp [hux, huy] at hcol
    · have hsub : ({u, x, y} : Finset (Fin 5)) ⊆ S \ S.filter (G.Adj u) := by
        intro w hw
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw
        rcases hw with rfl | rfl | rfl <;> simp [Finset.mem_sdiff, *]
      have h3 : ({u, x, y} : Finset (Fin 5)).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp [G.ne_of_adj hxy]
        · simp [show u ≠ x from fun h => huy (h ▸ hxy), show u ≠ y from fun h => hux (h ▸ hxy.symm)]
      have hsdiff : (S \ S.filter (G.Adj u)).card = S.card - (S.filter (G.Adj u)).card :=
        Finset.card_sdiff_of_subset (Finset.filter_subset _ _)
      have := Finset.card_le_card hsub
      omega
  -- Case 1: some vertex has degree ≥ 3, then `G` itself is bipartite.
  by_cases hdeg : ∃ v : Fin 5, 3 ≤ (G.neighborFinset v).card
  · obtain ⟨v, hv⟩ := hdeg
    have hfilt : (Finset.univ.filter (G.Adj v)).card = (G.neighborFinset v).card := by
      congr 1; ext w; simp [SimpleGraph.mem_neighborFinset]
    obtain ⟨c, hc⟩ := hbip_of_deg Finset.univ v (Finset.mem_univ v)
      (by rw [hfilt, Finset.card_univ, Fintype.card_fin]; omega)
    exact ⟨G, le_rfl, ⟨SimpleGraph.Coloring.mk c fun hxy => hc _ (Finset.mem_univ _) _
      (Finset.mem_univ _) hxy⟩, by simp⟩
  · -- Case 2: every vertex has degree ≤ 2. 2-color `S = univ.erase 0` structurally.
    push Not at hdeg
    let S : Finset (Fin 5) := Finset.univ.erase 0
    have h4 : ∃ c : Fin 5 → Fin 2, ∀ x ∈ S, ∀ y ∈ S, G.Adj x y → c x ≠ c y := by
      by_cases h2 : ∃ u ∈ S, 2 ≤ (S.filter (G.Adj u)).card
      · obtain ⟨u, hu, hcu⟩ := h2
        exact hbip_of_deg S u hu (by simp [S]; omega)
      · push Not at h2
        refine ⟨fun u => if ∃ w ∈ S, w < u ∧ G.Adj u w then 1 else 0, fun x hx y hy hxy => ?_⟩
        have hlt_col : ∀ a ∈ S, ∀ b ∈ S, a < b → G.Adj a b →
            (if ∃ w ∈ S, w < a ∧ G.Adj a w then (1 : Fin 2) else 0) ≠
            (if ∃ w ∈ S, w < b ∧ G.Adj b w then 1 else 0) := by
          intro a ha b hb hab hadj
          have hb1 : ∃ w ∈ S, w < b ∧ G.Adj b w := ⟨a, ha, hab, hadj.symm⟩
          have ha0 : ¬ ∃ w ∈ S, w < a ∧ G.Adj a w := by
            rintro ⟨w, hw, hwa, haw⟩
            have hsub : ({w, b} : Finset (Fin 5)) ⊆ S.filter (G.Adj a) := by
              intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
              rcases hz with rfl | rfl <;> simp [Finset.mem_filter, *]
            have hne : w ≠ b := ne_of_lt (hwa.trans hab)
            have := Finset.card_le_card hsub
            rw [Finset.card_pair hne] at this
            have := h2 a ha
            omega
          simp [ha0, hb1]
        rcases lt_or_gt_of_ne (G.ne_of_adj hxy) with hlt | hgt
        · exact hlt_col x hx y hy hlt hxy
        · exact (hlt_col y hy x hx hgt hxy.symm).symm
    obtain ⟨c, hc⟩ := h4
    by_cases hsame : ∃ k : Fin 2, ∀ u : Fin 5, G.Adj 0 u → c u = k
    · obtain ⟨k, hk⟩ := hsame
      refine ⟨G, le_rfl, ⟨SimpleGraph.Coloring.mk (fun u => if u = 0 then 1 - k else c u) ?_⟩,
        by simp⟩
      intro x y hxy
      by_cases hx : x = 0 <;> by_cases hy : y = 0
      · subst hx hy; exact absurd hxy (G.loopless.irrefl 0)
      · subst hx; simp only [ite_true, hy, ite_false, hk y hxy]; fin_cases k <;> decide
      · subst hy; simp only [hx, ite_false, ite_true, hk x hxy.symm]; fin_cases k <;> decide
      · simp only [hx, hy, ite_false]
        exact hc x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩) y
          (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩) hxy
    · push Not at hsame
      obtain ⟨u₀, hu₀, hcu₀⟩ := hsame 1
      obtain ⟨u₁, hu₁, hcu₁⟩ := hsame 0
      have hcu₀' : c u₀ = 0 := by omega
      have hcu₁' : c u₁ = 1 := by omega
      have hu_ne : u₀ ≠ u₁ := fun h => by rw [h, hcu₁'] at hcu₀'; exact absurd hcu₀' (by decide)
      have hN0 : G.neighborFinset 0 = {u₀, u₁} := by
        have hsub : ({u₀, u₁} : Finset (Fin 5)) ⊆ G.neighborFinset 0 := by
          intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw
          rcases hw with rfl | rfl <;> exact (G.mem_neighborFinset 0 _).mpr (by assumption)
        exact (Finset.eq_of_subset_of_card_le hsub
          (by rw [Finset.card_pair hu_ne]; have := hdeg 0; omega)).symm
      let H := G.deleteEdges {s(0, u₀)}
      refine ⟨H, SimpleGraph.deleteEdges_le _, ⟨SimpleGraph.Coloring.mk
        (fun u => if u = 0 then 0 else c u) ?_⟩, ?_⟩
      · intro x y ⟨hxy, hne_e⟩
        by_cases hx : x = 0
        · subst hx
          have hy0 : y ≠ 0 := (G.ne_of_adj hxy).symm
          have hymem : y ∈ ({u₀, u₁} : Finset (Fin 5)) :=
            hN0 ▸ (G.mem_neighborFinset 0 y).mpr hxy
          simp only [Finset.mem_insert, Finset.mem_singleton] at hymem
          rcases hymem with rfl | rfl
          · exact absurd ⟨Set.mem_singleton _, hy0.symm⟩ hne_e
          · simp [hy0, hcu₁']
        · by_cases hy : y = 0
          · subst hy
            have hxmem : x ∈ ({u₀, u₁} : Finset (Fin 5)) :=
              hN0 ▸ (G.mem_neighborFinset 0 x).mpr hxy.symm
            simp only [Finset.mem_insert, Finset.mem_singleton] at hxmem
            rcases hxmem with rfl | rfl
            · exact absurd ⟨by simp [Sym2.eq_swap], hx⟩ hne_e
            · simp [hx, hcu₁']
          · simp only [hx, hy, ite_false]
            exact hc x (Finset.mem_erase.mpr ⟨hx, Finset.mem_univ _⟩) y
              (Finset.mem_erase.mpr ⟨hy, Finset.mem_univ _⟩) hxy
      · refine (Finset.card_le_card (t := {s(0, u₀)}) fun e he => ?_).trans
          (by rw [Finset.card_singleton])
        simp only [Finset.mem_sdiff, mem_edgeFinset, H, SimpleGraph.edgeSet_deleteEdges,
          Set.mem_sdiff, Set.mem_singleton_iff, not_and, not_not] at he
        exact Finset.mem_singleton.mpr (he.2 he.1)

open scoped Classical in
/--
There exists a triangle-free graph on $5$ vertices such that at least $1$ edge must be removed
to make it bipartite. This shows the bound in `erdos_23_n1` is tight.
-/
@[category test, AMS 5]
theorem erdos_23.variants.n1_tight :
    ∃ (G : SimpleGraph (Fin 5)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 5)),
        H ≤ G → H.IsBipartite → 1 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  -- The `5`-cycle is triangle-free, and a bipartite subgraph missing no edge would be the
  -- `5`-cycle itself, which has chromatic number `3`.
  refine ⟨cycleGraph 5, by unfold CliqueFree; decide +kernel, fun H hHG hH => ?_⟩
  by_contra hcon
  have h0 := Finset.card_eq_zero.1 (Nat.lt_one_iff.1 (not_le.1 hcon))
  have hsub := Finset.sdiff_eq_empty_iff_subset.1 h0
  rw [Finset.subset_iff] at hsub
  simp only [mem_edgeFinset] at hsub
  have hGH : cycleGraph 5 ≤ H := edgeSet_subset_edgeSet.1 fun _ he => hsub he
  obtain rfl : H = cycleGraph 5 := le_antisymm hHG hGH
  have h2 := hH.chromaticNumber_le
  rw [chromaticNumber_cycleGraph_of_odd 5 (by norm_num) (by decide)] at h2
  exact absurd h2 (by decide)

open scoped Classical in
/--
Every triangle-free graph on $25$ vertices can be made bipartite by removing at most $25$
edges.

This is the $n = 5$ case of Erdős Problem 23.  It follows from the high-density range of
Balogh-Clemen-Lidicky together with McKay's complete catalogue of the 23-vertex extremal
graphs for bipartization of triangle-free graphs.
-/
@[category research solved, AMS 5]
theorem erdos_23.variants.n5 :
    ∀ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 → ∃ (H : SimpleGraph (Fin 25)),
        H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ 25 := by
  sorry

open scoped Classical in
/--
There exists a triangle-free graph on $25$ vertices such that at least $25$ edges must be
removed to make it bipartite.  The balanced blow-up of $C_5$ with five parts of size $5$
witnesses this.
-/
@[category research solved, AMS 5]
theorem erdos_23.variants.n5_tight :
    ∃ (G : SimpleGraph (Fin 25)), G.CliqueFree 3 ∧ ∀ (H : SimpleGraph (Fin 25)),
        H ≤ G → H.IsBipartite → 25 ≤ (G.edgeFinset \ H.edgeFinset).card := by
  sorry

/--
The blow-up of the 5-cycle $C_5$: replace each vertex of $C_5$ with an independent set of $n$
vertices, and connect two vertices iff their corresponding vertices in $C_5$ are adjacent.
The vertex set is $\mathbb{Z}/5\mathbb{Z} \times \{0, \ldots, n-1\}$, where $(i, a)$ and $(j, b)$
are adjacent iff $j = i + 1$ or $i = j + 1$ in $\mathbb{Z}/5\mathbb{Z}$.
-/
def blowupC5 (n : ℕ) : SimpleGraph (ZMod 5 × Fin n) :=
  SimpleGraph.fromRel fun (i, _) (j, _) => i + 1 = j ∨ j + 1 = i

open scoped Classical in
/--
The blow-up of $C_5$ shows that the bound $n^2$ in Erdős Problem 23 is tight:
any bipartite subgraph must omit at least $n^2$ edges.
-/
@[category test, AMS 5]
theorem blowupC5_tight (n : ℕ) (_hn : 0 < n) (H : SimpleGraph (ZMod 5 × Fin n))
    (hH : H ≤ blowupC5 n) (hBip : H.IsBipartite) :
    n ^ 2 ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card := by
  have _ := hH
  obtain ⟨c⟩ := hBip
  let badPairs (i : ZMod 5) : Finset (Fin n × Fin n) :=
    Finset.univ.filter fun p => c (i, p.1) = c (i + 1, p.2)
  let badAll : Finset (Σ _ : ZMod 5, Fin n × Fin n) := Finset.univ.sigma badPairs
  let toEdge : (Σ _ : ZMod 5, Fin n × Fin n) → Sym2 (ZMod 5 × Fin n) :=
    fun ⟨i, x, y⟩ => s((i, x), (i + 1, y))
  have hinj : Set.InjOn toEdge (badAll : Set _) := by
    intro ⟨i, x, y⟩ _ ⟨j, x', y'⟩ _ heq
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · cases h1; cases h2; rfl
    · have hi : i = j + 1 := congrArg Prod.fst h1
      have hj : i + 1 = j := congrArg Prod.fst h2
      have h20 : (1 + 1 : ZMod 5) = 0 := by
        simpa [add_assoc] using congrArg (· - j) (show j + 1 + 1 = j by rw [← hi, hj])
      exact absurd h20 (by decide)
  have hmaps : Finset.image toEdge badAll ⊆ (blowupC5 n).edgeFinset \ H.edgeFinset := by
    intro e he
    obtain ⟨⟨i, x, y⟩, hmem, rfl⟩ := Finset.mem_image.mp he
    have hcol : c (i, x) = c (i + 1, y) := (Finset.mem_filter.mp (Finset.mem_sigma.mp hmem).2).2
    refine Finset.mem_sdiff.mpr ⟨mem_edgeFinset.mpr ⟨fun hEq => ?_, Or.inl (Or.inl rfl)⟩,
      fun hadj => c.valid (mem_edgeFinset.mp hadj) hcol⟩
    exact absurd (by simpa using congrArg (fun p => p.1 - i) hEq : (0 : ZMod 5) = 1) (by decide)
  have hcard_le : badAll.card ≤ ((blowupC5 n).edgeFinset \ H.edgeFinset).card :=
    (Finset.card_image_of_injOn hinj).symm.trans_le (Finset.card_le_card hmaps)
  let a (i : ZMod 5) : ℕ := (Finset.univ.filter fun x : Fin n => c (i, x) = 0).card
  let b (i : ZMod 5) : ℕ := (Finset.univ.filter fun x : Fin n => c (i, x) = 1).card
  have hab : ∀ i : ZMod 5, a i + b i = n := fun i => by
    have h1 : (Finset.univ.filter fun x : Fin n => c (i, x) = 1) =
        Finset.univ.filter fun x : Fin n => ¬ c (i, x) = 0 := by
      ext x; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    dsimp only [a, b]
    rw [h1, Finset.card_filter_add_card_filter_not, Finset.card_univ, Fintype.card_fin]
  have hbad_eq : ∀ i : ZMod 5, (badPairs i).card = a i * a (i + 1) + b i * b (i + 1) := by
    intro i
    let A0 := Finset.univ.filter fun x : Fin n => c (i, x) = 0
    let A1 := Finset.univ.filter fun x : Fin n => c (i, x) = 1
    let B0 := Finset.univ.filter fun y : Fin n => c (i + 1, y) = 0
    let B1 := Finset.univ.filter fun y : Fin n => c (i + 1, y) = 1
    have hdisj : Disjoint (A0 ×ˢ B0) (A1 ×ˢ B1) :=
      Finset.disjoint_left.mpr fun p hp0 hp1 => by
        have h0 := (Finset.mem_filter.mp (Finset.mem_product.mp hp0).1).2
        have h1 := (Finset.mem_filter.mp (Finset.mem_product.mp hp1).1).2
        omega
    have heq : badPairs i = (A0 ×ˢ B0) ∪ (A1 ×ˢ B1) := by
      ext ⟨x, y⟩
      simp only [badPairs, A0, A1, B0, B1, Finset.mem_filter, Finset.mem_union,
        Finset.mem_product, Finset.mem_univ, true_and]
      omega
    rw [heq, Finset.card_union_of_disjoint hdisj, Finset.card_product, Finset.card_product]
  have hsum_eq : badAll.card = ∑ i : ZMod 5, (a i * a (i + 1) + b i * b (i + 1)) := by
    rw [Finset.card_sigma]
    exact Finset.sum_congr rfl fun i _ => hbad_eq i
  suffices hineq : n ^ 2 ≤ ∑ i : ZMod 5, (a i * a (i + 1) + b i * b (i + 1)) from
    hineq.trans (hsum_eq ▸ hcard_le)
  zify
  have hsum5 : ∑ i : ZMod 5, ((a i : ℤ) * a (i + 1) + b i * b (i + 1)) =
      ((a 0 : ℤ) * a 1 + b 0 * b 1) + (a 1 * a 2 + b 1 * b 2) +
      (a 2 * a 3 + b 2 * b 3) + (a 3 * a 4 + b 3 * b 4) + (a 4 * a 0 + b 4 * b 0) := by
    rw [show (Finset.univ : Finset (ZMod 5)) = {0, 1, 2, 3, 4} by decide,
      Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_insert (by decide), Finset.sum_insert (by decide), Finset.sum_singleton]
    rw [show (0 : ZMod 5) + 1 = 1 by decide, show (1 : ZMod 5) + 1 = 2 by decide,
      show (2 : ZMod 5) + 1 = 3 by decide, show (3 : ZMod 5) + 1 = 4 by decide,
      show (4 : ZMod 5) + 1 = 0 by decide]
    ring
  rw [hsum5]
  have h0 : (a 0 : ℤ) + b 0 = n := by exact_mod_cast hab 0
  have h1 : (a 1 : ℤ) + b 1 = n := by exact_mod_cast hab 1
  have h2 : (a 2 : ℤ) + b 2 = n := by exact_mod_cast hab 2
  have h3 : (a 3 : ℤ) + b 3 = n := by exact_mod_cast hab 3
  have h4 : (a 4 : ℤ) + b 4 = n := by exact_mod_cast hab 4
  rcases le_total (n : ℤ) (a 2 + a 4) with hge | hle <;> nlinarith

open scoped Classical in
/--
Can every triangle-free graph on $5n$ vertices be made bipartite by deleting at most $n^2$ edges?
-/
@[category research open, question, AMS 5]
theorem erdos_23 :
    ∀ (n : ℕ) (V : Type) [Fintype V], Fintype.card V = 5 * n →
      ∀ (G : SimpleGraph V), G.CliqueFree 3 →
        ∃ (H : SimpleGraph V),
          H ≤ G ∧ H.IsBipartite ∧ (G.edgeFinset \ H.edgeFinset).card ≤ n^2 := by
  sorry

-- TODO: add the remaining variants/statements/comments

end Erdos23
