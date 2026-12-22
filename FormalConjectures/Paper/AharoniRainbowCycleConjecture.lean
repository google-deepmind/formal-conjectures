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
# Aharoni's rainbow cycle conjecture (2017)

Let $G$ be a simple graph on $n$ vertices whose edges are coloured with $n$ colours, each
colour class having size at least $k$. Aharoni conjectured that $G$ contains a rainbow cycle
of length at most $\lceil n/k \rceil$.

The case $k = 1$ holds because every $n$-vertex graph with $n$ edges contains a cycle. The
case $k = 2$ is known. The exact bound remains open for $k = 3$. Hompe and Huynh proved the
bound up to an additive constant depending on $k$. Hao, Lei, Liu, and Xu proved the uniform
bound $n/k + 5000$.

*References:*
* R. Aharoni, rainbow cycle conjecture, 2017.
* P. Hompe and T. Huynh, *Aharoni's rainbow cycle conjecture holds up to an additive
  constant*, J. Combin. Theory Ser. B **172** (2025), 80–93.
  [arXiv:2212.05697](https://arxiv.org/abs/2212.05697)
* Y. Hao, H. Lei, J. Liu, and Z. Xu, *A uniform additive bound on rainbow girth in Aharoni's
  conjecture*, 2026. [arXiv:2611.39670](https://arxiv.org/abs/2611.39670)
-/

@[expose] public section

open Finset SimpleGraph

namespace AharoniRainbowCycleConjecture

/-- A family of pairwise disjoint edge classes of `G`, each of size at least `k`. -/
def IsLargeDisjointEdgeFamily {n : ℕ} (G : SimpleGraph (Fin n))
    (E : Fin n → Finset (Sym2 (Fin n))) (k : ℕ) : Prop :=
  (∀ i, ∀ e ∈ E i, e ∈ G.edgeSet) ∧
    (Pairwise fun i j => Disjoint (E i) (E j)) ∧
      ∀ i, k ≤ (E i).card

/-- A cycle is rainbow for `E` if its edges lie in pairwise distinct classes of `E`. -/
def IsRainbowCycle {n : ℕ} (G : SimpleGraph (Fin n)) (E : Fin n → Finset (Sym2 (Fin n)))
    {v : Fin n} (p : G.Walk v v) : Prop :=
  p.IsCycle ∧ ∃ f : Sym2 (Fin n) → Fin n,
    (∀ e ∈ p.edges, e ∈ E (f e)) ∧ (p.edges.map f).Nodup

/--
**Aharoni's rainbow cycle conjecture (2017).**

If a simple graph on $n$ vertices has $n$ pairwise disjoint edge classes, each of size at
least $k$, then it contains a rainbow cycle of length at most $\lceil n/k \rceil$.
-/
@[category research open, AMS 5]
theorem aharoni_rainbow_cycle_conjecture {n k : ℕ} (hn : 1 ≤ n) (hk : 1 ≤ k)
    (G : SimpleGraph (Fin n)) (E : Fin n → Finset (Sym2 (Fin n)))
    (hE : IsLargeDisjointEdgeFamily G E k) :
    ∃ (v : Fin n) (p : G.Walk v v),
      IsRainbowCycle G E p ∧ p.length ≤ (n + k - 1) / k := by
  sorry

/-- Every rainbow cycle has length at least $3$. -/
@[category test, AMS 5]
theorem rainbow_cycle_length_ge_three {n : ℕ} {G : SimpleGraph (Fin n)}
    {E : Fin n → Finset (Sym2 (Fin n))} {v : Fin n} {p : G.Walk v v}
    (hp : IsRainbowCycle G E p) :
    3 ≤ p.length :=
  hp.1.isCircuit.three_le_length

/-- Every rainbow cycle on `Fin n` has length at most $n$. -/
@[category test, AMS 5]
theorem rainbow_cycle_length_le_card {n : ℕ} {G : SimpleGraph (Fin n)}
    {E : Fin n → Finset (Sym2 (Fin n))} {v : Fin n} {p : G.Walk v v}
    (hp : IsRainbowCycle G E p) :
    p.length ≤ n := by
  have hnodup : p.support.tail.Nodup := hp.1.support_nodup
  have hlen : p.support.tail.length = p.length := by
    simp [Walk.length_support]
  simpa [hlen] using hnodup.length_le_card

open scoped Classical in
/-- If $1 \le n \le 2k$, no graph on `Fin n` has $n$ pairwise disjoint edge classes of size
at least $k$. -/
@[category test, AMS 5]
theorem aharoni_vacuous_of_two_mul_ge {n k : ℕ} (hn : 1 ≤ n) (hk : n ≤ 2 * k)
    (G : SimpleGraph (Fin n)) (E : Fin n → Finset (Sym2 (Fin n)))
    (hE : IsLargeDisjointEdgeFamily G E k) :
    False := by
  obtain ⟨hmem, hdisj, hcard⟩ := hE
  let U := univ.biUnion E
  have hU : U.card = ∑ i, (E i).card :=
    card_biUnion fun i _ j _ hij => hdisj hij
  have hge : n * k ≤ U.card := by
    have : ∑ _i : Fin n, k ≤ ∑ i, (E i).card :=
      sum_le_sum fun i _ => hcard i
    simpa [hU] using this
  have hsub : ∀ e ∈ U, e ∈ G.edgeSet := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact hmem i e hi
  have hcardG : U.card ≤ G.edgeFinset.card := by
    refine card_le_card ?_
    intro e he
    simpa using hsub e he
  have htop : G.edgeFinset.card ≤ n.choose 2 := by
    simpa using card_edgeFinset_le_card_choose_two (G := G)
  have htwo : 2 * n.choose 2 = n * (n - 1) := by
    have hsum := sum_degrees_eq_twice_card_edges (⊤ : SimpleGraph (Fin n))
    have hdeg : ∑ v : Fin n, (⊤ : SimpleGraph (Fin n)).degree v = n * (n - 1) := by
      simp [complete_graph_degree]
    have hcard : (⊤ : SimpleGraph (Fin n)).edgeFinset.card = n.choose 2 := by
      simpa using card_edgeFinset_top_eq_card_choose_two (V := Fin n)
    omega
  have hlt : n - 1 < 2 * k := by omega
  have hmul : n * (n - 1) < n * (2 * k) :=
    Nat.mul_lt_mul_of_pos_left hlt (by omega)
  have hchoose : n.choose 2 < n * k := by
    have : 2 * n.choose 2 < 2 * (n * k) := by
      calc
        2 * n.choose 2 = n * (n - 1) := htwo
        _ < n * (2 * k) := hmul
        _ = 2 * (n * k) := by ring
    exact Nat.lt_of_mul_lt_mul_left this
  omega

/-- The triangle `0 → 1 → 2 → 0` in a graph containing those three edges. -/
def triangleWalk {G : SimpleGraph (Fin 3)}
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) (h20 : G.Adj 2 0) : G.Walk 0 0 :=
  Walk.cons h01 (Walk.cons h12 (Walk.cons h20 Walk.nil))

@[category API, AMS 5]
lemma triangleWalk_isCycle {G : SimpleGraph (Fin 3)}
    (h01 : G.Adj 0 1) (h12 : G.Adj 1 2) (h20 : G.Adj 2 0) :
    (triangleWalk h01 h12 h20).IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  simp [triangleWalk, Walk.edges, Walk.support]

open scoped Classical in
/-- For $n = 3$ and $k = 1$, the three colour classes partition the edges of $K_3$ and form a
rainbow triangle. -/
@[category test, AMS 5]
theorem aharoni_three_one (G : SimpleGraph (Fin 3))
    (E : Fin 3 → Finset (Sym2 (Fin 3)))
    (hE : IsLargeDisjointEdgeFamily G E 1) :
    ∃ (v : Fin 3) (p : G.Walk v v),
      IsRainbowCycle G E p ∧ p.length ≤ (3 + 1 - 1) / 1 := by
  obtain ⟨hmem, hdisj, hcard⟩ := hE
  let U := univ.biUnion E
  have hU : U.card = ∑ i, (E i).card :=
    card_biUnion fun i _ j _ hij => hdisj hij
  have hge : 3 ≤ U.card := by
    have : ∑ _i : Fin 3, 1 ≤ ∑ i, (E i).card :=
      sum_le_sum fun i _ => hcard i
    simpa [hU] using this
  have hsub : U ⊆ G.edgeFinset := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    simpa using hmem i e hi
  have hGcard : 3 ≤ G.edgeFinset.card :=
    hge.trans (card_le_card hsub)
  have htopcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by
    decide
  have hGle : G.edgeFinset.card ≤ 3 := by
    have := card_edgeFinset_le_card_choose_two (G := G)
    have hchoose : (3 : ℕ).choose 2 = 3 := by decide
    simpa [hchoose] using this
  have hGcard' : G.edgeFinset.card = 3 := le_antisymm hGle hGcard
  have hGtop : G = ⊤ := by
    apply edgeSet_injective
    have hsubG : G.edgeFinset ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
      edgeFinset_mono le_top
    have heq : G.edgeFinset = (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
      eq_of_subset_of_card_le hsubG (by omega)
    ext e
    simp [← mem_edgeFinset, heq]
  subst hGtop
  have h01 : (⊤ : SimpleGraph (Fin 3)).Adj 0 1 := by simp
  have h12 : (⊤ : SimpleGraph (Fin 3)).Adj 1 2 := by simp
  have h20 : (⊤ : SimpleGraph (Fin 3)).Adj 2 0 := by simp
  have hsubTop : U ⊆ (⊤ : SimpleGraph (Fin 3)).edgeFinset := by
    intro e he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp he
    exact mem_edgeFinset.mpr (hmem i e hi)
  have hcover : ∀ e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet, ∃ i, e ∈ E i := by
    intro e he
    have hUeq : U = (⊤ : SimpleGraph (Fin 3)).edgeFinset :=
      eq_of_subset_of_card_le hsubTop (by omega)
    have : e ∈ U := by
      rw [hUeq]
      exact mem_edgeFinset.mpr he
    obtain ⟨i, _, hi⟩ := mem_biUnion.mp this
    exact ⟨i, hi⟩
  have hsum : ∑ i, (E i).card = 3 := by
    have hUcard : U.card = 3 := le_antisymm (card_le_card hsubTop |>.trans_eq htopcard) hge
    omega
  have hcard1 : ∀ i, (E i).card = 1 := by
    intro i
    have hrest : 2 ≤ ∑ j ∈ univ.erase i, (E j).card := by
      have : ∑ j ∈ univ.erase i, 1 ≤ ∑ j ∈ univ.erase i, (E j).card :=
        sum_le_sum fun j _ => hcard j
      simpa using this
    have hsplit : ∑ j ∈ univ.erase i, (E j).card + (E i).card = 3 := by
      rw [sum_erase_add _ _ (mem_univ i), hsum]
    have := hcard i
    omega
  let f : Sym2 (Fin 3) → Fin 3 := fun e =>
    if h : ∃ i, e ∈ E i then Classical.choose h else 0
  have hf : ∀ e ∈ (triangleWalk h01 h12 h20).edges, e ∈ E (f e) := by
    intro e he
    have hedge : e ∈ (⊤ : SimpleGraph (Fin 3)).edgeSet :=
      (triangleWalk h01 h12 h20).edges_subset_edgeSet he
    have hex : ∃ i, e ∈ E i := hcover e hedge
    simp [f, hex, Classical.choose_spec hex]
  have hnodup : ((triangleWalk h01 h12 h20).edges.map f).Nodup := by
    have hedges : (triangleWalk h01 h12 h20).edges = [s(0, 1), s(1, 2), s(2, 0)] := by
      simp [triangleWalk, Walk.edges]
    have hne01 : s((0 : Fin 3), 1) ≠ s(1, 2) := by decide
    have hne02 : s((0 : Fin 3), 1) ≠ s(2, 0) := by decide
    have hne12 : s((1 : Fin 3), 2) ≠ s(2, 0) := by decide
    have hcolor : ∀ e e', e ∈ (triangleWalk h01 h12 h20).edges →
        e' ∈ (triangleWalk h01 h12 h20).edges → f e = f e' → e = e' := by
      intro e e' he he' hff
      have h1 : e ∈ E (f e) := hf e he
      have h2 : e' ∈ E (f e) := by simpa [hff] using hf e' he'
      exact (card_le_one.mp (le_of_eq (hcard1 (f e)))) e h1 e' h2
    have hm01 : s((0 : Fin 3), 1) ∈ (triangleWalk h01 h12 h20).edges := by
      simp [triangleWalk, Walk.edges_cons, Walk.edges_nil]
    have hm12 : s((1 : Fin 3), 2) ∈ (triangleWalk h01 h12 h20).edges := by
      simp [triangleWalk, Walk.edges_cons, Walk.edges_nil]
    have hm20 : s((2 : Fin 3), 0) ∈ (triangleWalk h01 h12 h20).edges := by
      simp [triangleWalk, Walk.edges_cons, Walk.edges_nil]
    have hmap : ((triangleWalk h01 h12 h20).edges.map f) =
        [f s(0, 1), f s(1, 2), f s(2, 0)] := by
      simp [hedges]
    rw [hmap]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · intro hmem
      rcases List.mem_cons.mp hmem with h | h
      · exact hne01 (hcolor _ _ hm01 hm12 h)
      · exact hne02 (hcolor _ _ hm01 hm20 (List.mem_singleton.mp h))
    · refine List.nodup_cons.mpr ⟨?_, List.nodup_singleton _⟩
      intro hmem
      exact hne12 (hcolor _ _ hm12 hm20 (List.mem_singleton.mp hmem))
  refine ⟨0, triangleWalk h01 h12 h20, ⟨triangleWalk_isCycle h01 h12 h20, f, hf, hnodup⟩, ?_⟩
  simp [triangleWalk]

end AharoniRainbowCycleConjecture
