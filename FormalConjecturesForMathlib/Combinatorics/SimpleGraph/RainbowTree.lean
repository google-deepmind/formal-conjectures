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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.ChromaticIndex
public meta import FormalConjecturesUtil.Attributes.Basic
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Rainbow spanning trees and decompositions

Shared predicates for rainbow subgraphs, rainbow spanning trees, and rainbow spanning tree
partitions under `SimpleGraph.EdgeLabeling` and `SimpleGraph.IsProperEdgeColoring`, together with
the standard matching-coloured `K₄` obstruction.

*References:*
- [BH96] R. A. Brualdi and S. Hollingsworth, *Multicolored trees in complete graphs*,
  J. Combin. Theory Ser. B **68** (1996), no. 2, 310–313.
  [doi:10.1006/jctb.1996.0071](https://doi.org/10.1006/jctb.1996.0071)
-/

@[expose] public section

namespace SimpleGraph

variable {V α : Type*}

/-- A subgraph `H` is **rainbow** under an edge colouring `c : G.EdgeLabeling α` if distinct edges
of `G` lying in `H` receive distinct colours. -/
def IsRainbowSubgraph {G : SimpleGraph V} (c : G.EdgeLabeling α) (H : SimpleGraph V) : Prop :=
  ∀ ⦃e f : G.edgeSet⦄, e.1 ∈ H.edgeSet → f.1 ∈ H.edgeSet → c e = c f → e = f

/-- A spanning tree `T` of `G` is a **rainbow spanning tree** under `c : G.EdgeLabeling α` if
`T ≤ G`, `T.IsTree`, and `T` is rainbow under `c`. -/
def IsRainbowSpanningTree {G : SimpleGraph V} (c : G.EdgeLabeling α) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ IsRainbowSubgraph c T

/-- A family `T : Fin k → SimpleGraph V` is a **rainbow spanning tree partition** of `G` under
`c : G.EdgeLabeling α` if each `T i` is a rainbow spanning tree of `G` and every edge of `G`
belongs to a unique `T i`. -/
def IsRainbowSpanningTreePartition {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeLabeling α) (T : Fin k → SimpleGraph V) : Prop :=
  (∀ i, IsRainbowSpanningTree c (T i)) ∧
  (∀ e ∈ G.edgeSet, ∃! i, e ∈ (T i).edgeSet)

/-- The edgeless graph is trivially rainbow under any edge colouring. -/
@[category API, AMS 5]
lemma isRainbowSubgraph_bot {G : SimpleGraph V} (c : G.EdgeLabeling α) :
    IsRainbowSubgraph c ⊥ := by
  intro e _ he
  simp at he

/-- Under a proper edge colouring of the complete graph, every star is a rainbow spanning tree. -/
@[category API, AMS 5]
lemma starGraph_isRainbowSpanningTree_top {c : (⊤ : SimpleGraph V).EdgeLabeling α}
    (hc : (⊤ : SimpleGraph V).IsProperEdgeColoring c) (r : V) :
    IsRainbowSpanningTree c (starGraph r) := by
  refine ⟨le_top, isTree_starGraph r, ?_⟩
  intro e f he hf hcol
  by_contra hne
  have hr_e : r ∈ e.1 := by
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases (starGraph_adj.mp he).2 with rfl | rfl <;> simp
  have hr_f : r ∈ f.1 := by
    rcases f with ⟨f, _⟩
    induction f using Sym2.ind with
    | h a b =>
      rcases (starGraph_adj.mp hf).2 with rfl | rfl <;> simp
  exact hc e f hne ⟨r, hr_e, hr_f⟩ hcol

/-- The proper `3`-edge-colouring of `K₄` whose colour classes are the three perfect matchings. -/
def k4MatchingColoring : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (Fin 3) := fun e =>
  if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 0
  else if e.1 = s(0, 2) ∨ e.1 = s(1, 3) then 1
  else 2

/-- `k4MatchingColoring` is a proper `3`-edge-colouring of `K₄`. -/
@[category API, AMS 5]
lemma k4MatchingColoring_proper :
    (⊤ : SimpleGraph (Fin 4)).IsProperEdgeColoring k4MatchingColoring := by
  have hmem : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet,
      e.1 = s(0, 1) ∨ e.1 = s(2, 3) ∨ e.1 = s(0, 2) ∨ e.1 = s(1, 3) ∨
      e.1 = s(0, 3) ∨ e.1 = s(1, 2) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, top_adj] at he
      fin_cases a <;> fin_cases b <;> dsimp only <;> first | exact absurd rfl he | decide
  intro e f hne ⟨v, hve, hvf⟩
  rcases hmem e with he | he | he | he | he | he <;>
    rcases hmem f with hf | hf | hf | hf | hf | hf
  all_goals
    first
    | exact (hne (Subtype.ext (he.trans hf.symm))).elim
    | (simp [k4MatchingColoring, he, hf]; done)
    | (rw [he] at hve; rw [hf] at hvf; fin_cases v <;> simp at hve hvf)

def k4col (e : Sym2 (Fin 4)) : Fin 3 :=
  if e = s(0, 1) ∨ e = s(2, 3) then 0
  else if e = s(0, 2) ∨ e = s(1, 3) then 1
  else 2

@[category API, AMS 5]
lemma k4MatchingColoring_eq_k4col (e : (⊤ : SimpleGraph (Fin 4)).edgeSet) :
    k4MatchingColoring e = k4col e.1 := rfl

@[category API, AMS 5]
lemma k4col_eq_of_disjoint : ∀ a b : Fin 4, ∀ c d : Fin 4, a ≠ b → c ≠ d →
    s(a, b) ≠ s(c, d) → ¬ (a = c ∨ a = d ∨ b = c ∨ b = d) →
    k4col s(a, b) = k4col s(c, d) := by
  decide

@[category API, AMS 5]
lemma k4_edges_share_vertex_of_rainbow {T : SimpleGraph (Fin 4)}
    (hT : IsRainbowSpanningTree k4MatchingColoring T) :
    ∀ ⦃e f : Sym2 (Fin 4)⦄, e ∈ T.edgeSet → f ∈ T.edgeSet → e ≠ f →
      ∃ v, v ∈ e ∧ v ∈ f := by
  intro e f he hf hef
  by_contra h
  push Not at h
  have heG : e ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := edgeSet_mono hT.1 he
  have hfG : f ∈ (⊤ : SimpleGraph (Fin 4)).edgeSet := edgeSet_mono hT.1 hf
  have hcol : k4MatchingColoring ⟨e, heG⟩ = k4MatchingColoring ⟨f, hfG⟩ := by
    rw [k4MatchingColoring_eq_k4col, k4MatchingColoring_eq_k4col]
    induction e using Sym2.ind with
    | h a b =>
      induction f using Sym2.ind with
      | h c d =>
        have hab : a ≠ b := by
          have := (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet heG
          simpa using this
        have hcd : c ≠ d := by
          have := (⊤ : SimpleGraph (Fin 4)).not_isDiag_of_mem_edgeSet hfG
          simpa using this
        refine k4col_eq_of_disjoint a b c d hab hcd hef ?_
        rintro (h1 | h1 | h1 | h1)
        · exact h a (by simp) (by simp [h1])
        · exact h a (by simp) (by simp [h1])
        · exact h b (by simp) (by simp [h1])
        · exact h b (by simp) (by simp [h1])
  have := hT.2.2 (e := ⟨e, heG⟩) (f := ⟨f, hfG⟩) he hf hcol
  exact hef (congrArg Subtype.val this)

@[category API, AMS 5]
lemma exists_common_vertex_of_pairwise {T : SimpleGraph (Fin 4)} (hT : T.IsTree)
    (hp : ∀ ⦃e f : Sym2 (Fin 4)⦄, e ∈ T.edgeSet → f ∈ T.edgeSet → e ≠ f →
      ∃ v, v ∈ e ∧ v ∈ f) :
    ∃ r, ∀ e ∈ T.edgeSet, r ∈ e := by
  have : T.LocallyFinite := fun v => Fintype.ofFinite _
  obtain ⟨u, w, -, hdeg, -⟩ := hT.exists_ne_and_degree_eq_one
  obtain ⟨w', hw', huniq⟩ := (T.degree_eq_one_iff_existsUnique_adj).mp hdeg
  refine ⟨w', ?_⟩
  intro e he
  by_cases hew : w' ∈ e
  · exact hew
  have hleaf : s(u, w') ∈ T.edgeSet := hw'
  have hne : e ≠ s(u, w') := by
    intro h; apply hew; rw [h]; simp
  obtain ⟨v, hve, hvleaf⟩ := hp he hleaf hne
  rw [Sym2.mem_iff] at hvleaf
  rcases hvleaf with hvu | hvw
  · exfalso
    subst hvu
    induction e using Sym2.ind with
    | h a b =>
      rw [Sym2.mem_iff] at hve
      have hadje : T.Adj a b := he
      rcases hve with rfl | rfl
      · have hb : b = w' := huniq b hadje
        apply hew
        simp [hb]
      · have ha : a = w' := huniq a hadje.symm
        apply hew
        simp [ha]
  · exact hvw ▸ hve

@[category API, AMS 5]
lemma eq_starGraph_of_common_vertex {T : SimpleGraph (Fin 4)} (hT : T.IsTree) {r : Fin 4}
    (hr : ∀ e ∈ T.edgeSet, r ∈ e) : T = starGraph r := by
  have hle : T ≤ starGraph r := by
    intro a b hab
    have hmem : s(a, b) ∈ T.edgeSet := hab
    have := hr _ hmem
    rw [Sym2.mem_iff] at this
    rw [starGraph_adj]
    exact ⟨hab.ne, this.elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)⟩
  have hcardT : T.edgeSet.ncard = 3 := by
    have := hT.ncard_edgeSet_add_one (V := Fin 4)
    simp at this
    omega
  have hcardS : (starGraph r).edgeSet.ncard = 3 := by
    have := (isTree_starGraph r).ncard_edgeSet_add_one (V := Fin 4)
    simp at this
    omega
  have heq : T.edgeSet = (starGraph r).edgeSet := by
    apply Set.eq_of_subset_of_ncard_le (edgeSet_mono hle)
    rw [hcardT, hcardS]
  exact edgeSet_injective heq

@[category API, AMS 5]
lemma starGraph_edgeSet_inter_nonempty {r s : Fin 4} :
    ((starGraph r).edgeSet ∩ (starGraph s).edgeSet).Nonempty := by
  by_cases h : r = s
  · subst h
    refine ⟨s(r, r + 1), ?_⟩
    have hne : r ≠ r + 1 := by fin_cases r <;> decide
    simp [starGraph_adj, hne]
  · refine ⟨s(r, s), ?_⟩
    simp [starGraph_adj, h, Ne.symm h]

/-- The matching colouring of $K_4$ has no two edge-disjoint rainbow spanning trees. -/
@[category API, AMS 5]
theorem not_exists_disjoint_rainbowSpanningTree_k4MatchingColoring :
    ¬ ∃ T₁ T₂ : SimpleGraph (Fin 4),
      IsRainbowSpanningTree k4MatchingColoring T₁ ∧
      IsRainbowSpanningTree k4MatchingColoring T₂ ∧
      Disjoint T₁.edgeSet T₂.edgeSet := by
  rintro ⟨T₁, T₂, h₁, h₂, hd⟩
  obtain ⟨r, hr⟩ := exists_common_vertex_of_pairwise h₁.2.1
    (k4_edges_share_vertex_of_rainbow h₁)
  obtain ⟨s, hs⟩ := exists_common_vertex_of_pairwise h₂.2.1
    (k4_edges_share_vertex_of_rainbow h₂)
  rw [eq_starGraph_of_common_vertex h₁.2.1 hr, eq_starGraph_of_common_vertex h₂.2.1 hs] at hd
  obtain ⟨e, he⟩ := starGraph_edgeSet_inter_nonempty (r := r) (s := s)
  exact Set.disjoint_left.mp hd he.1 he.2

end SimpleGraph
