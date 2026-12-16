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
# Erdős Problem 716

*References:*
- [erdosproblems.com/716](https://www.erdosproblems.com/716)
- [BES73] Brown, W. G. and Erdős, P. and S\'os, V. T., Some extremal problems on {$r$}-graphs.
  (1973), 53--63.
- [RuSz78] Ruzsa, I. Z. and Szemer\'{e}di, E., Triple systems with no six points carrying three
  triangles. Combinatorics (Proc. Fifth Hungarian Colloq., Keszthely, 1976), Vol. II (1978), 939-945.
-/

@[expose] public section

namespace Erdos716

open Filter Asymptotics

section RuzsaSzemeredi

open Finset SimpleGraph

variable {n : ℕ} {H : Finset (Finset (Fin n))}

/-- Three distinct edges spanning at most six vertices give a `(6,3)` configuration. -/
@[category API, AMS 5]
private lemma contains_of_three (hn : 6 ≤ n) {e f g : Finset (Fin n)} (he : e ∈ H)
    (hf : f ∈ H) (hg : g ∈ H) (hef : e ≠ f) (heg : e ≠ g) (hfg : f ≠ g)
    (hcard : #(e ∪ f ∪ g) ≤ 6) : H.ContainsSubgraph 6 3 := by
  obtain ⟨S, hS, hSc⟩ := Finset.exists_superset_card_eq hcard (by simpa using hn)
  refine ⟨S, hSc, ?_⟩
  have : ({e, f, g} : Finset (Finset (Fin n))) ⊆ {x ∈ H | x ⊆ S} := by
    intro x hx
    simp only [mem_insert, mem_singleton] at hx
    simp only [mem_filter]
    rcases hx with rfl | rfl | rfl
    · exact ⟨he, fun y hy => hS (by simp [hy])⟩
    · exact ⟨hf, fun y hy => hS (by simp [hy])⟩
    · exact ⟨hg, fun y hy => hS (by simp [hy])⟩
  calc 3 = #({e, f, g} : Finset (Finset (Fin n))) := by
        rw [card_insert_of_notMem (by simp [hef, heg]), card_pair hfg]
    _ ≤ _ := card_le_card this

/-- The shadow graph: two vertices are adjacent if some edge contains both. -/
private def shadowGraph (H : Finset (Finset (Fin n))) : SimpleGraph (Fin n) :=
  SimpleGraph.fromRel fun x y => ∃ e ∈ H, x ∈ e ∧ y ∈ e

/-- Adjacency in the shadow graph. -/
@[category API, AMS 5]
private lemma shadowGraph_adj {x y : Fin n} :
    (shadowGraph H).Adj x y ↔ x ≠ y ∧ ∃ e ∈ H, x ∈ e ∧ y ∈ e := by
  simp only [shadowGraph, SimpleGraph.fromRel_adj]
  constructor
  · rintro ⟨hxy, ⟨e, he, hx, hy⟩ | ⟨e, he, hy, hx⟩⟩ <;> exact ⟨hxy, e, he, hx, hy⟩
  · rintro ⟨hxy, h⟩; exact ⟨hxy, Or.inl h⟩

/-- The edges sharing at most one vertex with every other edge. -/
private def linPart (H : Finset (Finset (Fin n))) : Finset (Finset (Fin n)) :=
  {e ∈ H | ∀ f ∈ H, f ≠ e → #(e ∩ f) ≤ 1}

section Admissible

variable (hn : 6 ≤ n) (hfree : ¬ H.ContainsSubgraph 6 3) (huni : H.IsUniform 3)
include hn hfree huni

/-- In a `(6,3)`-free `3`-uniform hypergraph, every triangle of the shadow graph is an edge. -/
@[category API, AMS 5]
private lemma mem_of_mem_cliqueFinset [DecidableRel (shadowGraph H).Adj] {t : Finset (Fin n)}
    (ht : t ∈ (shadowGraph H).cliqueFinset 3) : t ∈ H := by
  rw [mem_cliqueFinset_iff, is3Clique_iff] at ht
  simp only [shadowGraph_adj] at ht
  obtain ⟨a, b, c, ⟨hab, e₁, h₁, ha₁, hb₁⟩, ⟨hac, e₂, h₂, ha₂, hc₂⟩, ⟨hbc, e₃, h₃, hb₃, hc₃⟩,
    rfl⟩ := ht
  have hcard : ∀ e ∈ H, #e = 3 := huni
  have key : ∀ e ∈ H, a ∈ e → b ∈ e → c ∈ e → {a, b, c} ∈ H := by
    intro e he ha hb hc
    have hsub : ({a, b, c} : Finset (Fin n)) ⊆ e := by
      intro x hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    rwa [eq_of_subset_of_card_le hsub (by
      rw [hcard e he, card_insert_of_notMem (by simp [hab, hac]), card_pair hbc])]
  by_cases h12 : e₁ = e₂
  · exact key e₁ h₁ ha₁ hb₁ (h12 ▸ hc₂)
  by_cases h13 : e₁ = e₃
  · exact key e₁ h₁ ha₁ hb₁ (h13 ▸ hc₃)
  by_cases h23 : e₂ = e₃
  · exact key e₂ h₂ ha₂ (h23 ▸ hb₃) hc₂
  exfalso
  apply hfree
  refine contains_of_three hn h₁ h₂ h₃ h12 h13 h23 ?_
  have i12 : 1 ≤ #(e₁ ∩ e₂) := card_pos.2 ⟨a, mem_inter.2 ⟨ha₁, ha₂⟩⟩
  have i3 : 2 ≤ #((e₁ ∪ e₂) ∩ e₃) := by
    have : ({b, c} : Finset (Fin n)) ⊆ (e₁ ∪ e₂) ∩ e₃ := by
      intro x hx; simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl <;> simp [*]
    simpa [card_pair hbc] using card_le_card this
  have u12 := card_union_add_card_inter e₁ e₂
  have u3 := card_union_add_card_inter (e₁ ∪ e₂) e₃
  rw [hcard _ h₁, hcard _ h₂] at u12
  rw [hcard _ h₃] at u3
  omega

/-- An edge sharing two vertices with another edge has a vertex lying in no other edge. -/
@[category API, AMS 5]
private lemma exists_private {e f : Finset (Fin n)} (he : e ∈ H) (hf : f ∈ H) (hfe : f ≠ e)
    (hi : 2 ≤ #(e ∩ f)) : ∃ v ∈ e, ∀ g ∈ H, v ∈ g → g = e := by
  have hcard : ∀ e ∈ H, #e = 3 := huni
  have hnsub : ¬ e ⊆ f := fun h =>
    hfe (eq_of_subset_of_card_le h (by rw [hcard e he, hcard f hf])).symm
  obtain ⟨v, hve, hvf⟩ := not_subset.1 hnsub
  refine ⟨v, hve, fun g hg hvg => by_contra fun hge => hfree ?_⟩
  have hgf : g ≠ f := fun h => hvf (h ▸ hvg)
  refine contains_of_three hn he hf hg hfe.symm (Ne.symm hge) (Ne.symm hgf) ?_
  have i3 : 1 ≤ #((e ∪ f) ∩ g) := card_pos.2 ⟨v, by simp [hve, hvg]⟩
  have u12 := card_union_add_card_inter e f
  have u3 := card_union_add_card_inter (e ∪ f) g
  rw [hcard _ he, hcard _ hf] at u12
  rw [hcard _ hg] at u3
  omega

/-- All but at most `n` edges lie in `linPart H`. -/
@[category API, AMS 5]
private lemma card_le_linPart_add : #H ≤ #(linPart H) + n := by
  classical
  have hrest : #{e ∈ H | ¬ ∀ f ∈ H, f ≠ e → #(e ∩ f) ≤ 1} ≤ n := by
    have hv : ∀ e ∈ {e ∈ H | ¬ ∀ f ∈ H, f ≠ e → #(e ∩ f) ≤ 1},
        ∃ v ∈ e, ∀ g ∈ H, v ∈ g → g = e := by
      intro e he
      simp only [mem_filter, not_forall, not_le] at he
      obtain ⟨he, f, hf, hfe, hi⟩ := he
      exact exists_private hn hfree huni he hf hfe hi
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    choose! v hv using hv
    calc _ ≤ #(univ : Finset (Fin n)) := by
          refine card_le_card_of_injOn v (fun _ _ => mem_coe.2 (mem_univ _)) ?_
          intro e he e' he' hee'
          exact ((hv e' he').2 e (mem_filter.1 he).1 (hee' ▸ (hv e he).1))
      _ = n := by simp
  have := card_filter_add_card_filter_not (s := H) (fun e => ∀ f ∈ H, f ≠ e → #(e ∩ f) ≤ 1)
  rw [linPart]; omega

omit hn hfree in
/-- The edges of `linPart H` are triangles of the shadow graph. -/
@[category API, AMS 5]
private lemma linPart_subset [DecidableRel (shadowGraph H).Adj] :
    linPart H ⊆ (shadowGraph H).cliqueFinset 3 := by
  intro e he
  have he' := (mem_filter.1 he).1
  rw [mem_cliqueFinset_iff, isNClique_iff]
  exact ⟨fun x hx y hy hxy => shadowGraph_adj.2 ⟨hxy, e, he', hx, hy⟩, huni e he'⟩

omit hn hfree in
/-- The triangles of `linPart H` are edge-disjoint, so the shadow graph is far from
triangle-free. -/
@[category API, AMS 5]
private lemma far_of_le [DecidableRel (shadowGraph H).Adj] {ε : ℝ}
    (h : ε * ((Fintype.card (Fin n)) ^ 2 : ℕ) ≤ #(linPart H)) :
    (shadowGraph H).FarFromTriangleFree ε := by
  refine farFromTriangleFree_of_disjoint_triangles _ (linPart_subset huni) ?_ h
  intro e he f hf hef
  rw [← coe_inter, ← card_le_one_iff_subsingleton]
  exact (mem_filter.1 he).2 f (mem_filter.1 hf).1 (Ne.symm hef)

/-- The shadow graph has at most `#H` triangles. -/
@[category API, AMS 5]
private lemma card_cliqueFinset_le [DecidableRel (shadowGraph H).Adj] :
    #((shadowGraph H).cliqueFinset 3) ≤ #H :=
  card_le_card fun _ ht => mem_of_mem_cliqueFinset hn hfree huni ht

end Admissible

/-- The key estimate, via triangle removal: for `ε > 0` and `n` large, a `(6,3)`-free
`3`-uniform hypergraph on `n` vertices has fewer than `ε n² + n` edges. -/
@[category API, AMS 5]
private lemma card_lt_of_free (ε : ℝ) (hε : 0 < ε) (hn : 6 ≤ n)
    (hfree : ¬ H.ContainsSubgraph 6 3) (huni : H.IsUniform 3)
    (hbig : 2 / triangleRemovalBound ε < n) : (#H : ℝ) < ε * n ^ 2 + n := by
  classical
  have hδ := triangleRemovalBound_pos hε
  have hn2 : (2 : ℝ) ≤ n := by exact_mod_cast (show 2 ≤ n by omega)
  have hcardH : (#H : ℝ) ≤ #(linPart H) + n := by
    exact_mod_cast card_le_linPart_add hn hfree huni
  have hcl : (#((shadowGraph H).cliqueFinset 3) : ℝ) ≤ #H := by
    exact_mod_cast card_cliqueFinset_le hn hfree huni
  have hfc : ((Fintype.card (Fin n) ^ 2 : ℕ) : ℝ) = (n : ℝ) ^ 2 := by simp
  have hhalf : (#(linPart H) : ℝ) < n ^ 2 / 2 := by
    have hfar := far_of_le huni (ε := #(linPart H) / (n : ℝ) ^ 2) (by
      rw [hfc, div_mul_cancel₀ _ (by positivity)])
    have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
    have := hfar.lt_half
    rw [div_lt_iff₀ (by positivity)] at this
    linarith
  rcases lt_or_ge (#(linPart H) : ℝ) (ε * n ^ 2) with h | h
  · linarith
  exfalso
  have hfar := far_of_le huni (ε := ε) (by rwa [hfc])
  have h3 := hfar.le_card_cliqueFinset
  simp only [Fintype.card_fin] at h3
  have hδn : 2 < triangleRemovalBound ε * n := by rwa [div_lt_iff₀ hδ, mul_comm] at hbig
  have : triangleRemovalBound ε * (n : ℝ) ^ 3 < n ^ 2 := by nlinarith
  nlinarith

end RuzsaSzemeredi

/--
Let $\mathcal{F}$ be the family of all $3$-uniform hypergraphs with $6$ vertices and $3$ $3$-edges.
Is it true that
$$\mathrm{ex}_3(n,\mathcal{F})=o(n^2)?$$

The answer is yes, proved by Ruzsa and Szemerédi [RuSz78] (this is known as the Ruzsa-Szemerédi
problem).
-/
@[category research solved, question, AMS 5]
theorem erdos_716 :
    (fun n ↦ (Hypergraph.configurationExtremalNumber n 3 6 3 : ℝ)) =o[atTop]
      (fun n ↦ (n : ℝ) ^ 2) := by
  rw [isLittleO_iff]
  intro c hc
  filter_upwards [eventually_ge_atTop 6,
    eventually_gt_atTop ⌈2 / SimpleGraph.triangleRemovalBound (c / 2)⌉₊,
    eventually_ge_atTop ⌈2 / c⌉₊] with n h6 hbig hcn
  have hbig' : 2 / SimpleGraph.triangleRemovalBound (c / 2) < n :=
    (Nat.le_ceil _).trans_lt (by exact_mod_cast hbig)
  have hcn' : 2 / c ≤ n := (Nat.le_ceil _).trans (by exact_mod_cast hcn)
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity)]
  unfold Hypergraph.configurationExtremalNumber Hypergraph.extremalNumber
  refine le_trans (Nat.cast_le.2 (Finset.sup_le fun H hH => Nat.le_floor ?_))
    (Nat.floor_le (by positivity))
  simp only [Finset.mem_filter] at hH
  obtain ⟨hH1, hH2⟩ := hH
  have huni : H.IsUniform 3 := fun e he =>
    (Finset.mem_powersetCard.1 (Finset.mem_powerset.1 hH1 he)).2
  have := card_lt_of_free (c / 2) (half_pos hc) h6 hH2 huni hbig'
  have hnc : (n : ℝ) ≤ c / 2 * n ^ 2 := by
    rw [div_le_iff₀ hc] at hcn'
    nlinarith
  linarith

end Erdos716
