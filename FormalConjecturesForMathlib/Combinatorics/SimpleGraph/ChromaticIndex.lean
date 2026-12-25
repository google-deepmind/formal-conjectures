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

public import Mathlib.Combinatorics.SimpleGraph.Coloring.EdgeLabeling
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Proper edge colourings and the chromatic index

A proper edge colouring labels the edges of a graph so that incident edges have different
colours. Giving every edge its own colour yields the bound $\chi'(G) \le |E(G)|$.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- Two edges are **adjacent** if they share a vertex. -/
def EdgesAdjacent (e f : Sym2 V) : Prop := ∃ v, v ∈ e ∧ v ∈ f

/-- An edge labelling is a **proper edge colouring** if distinct adjacent edges receive
different colours. -/
def IsProperEdgeColoring {α : Type*} (c : G.EdgeLabeling α) : Prop :=
  ∀ e f : G.edgeSet, e ≠ f → EdgesAdjacent e.val f.val → c e ≠ c f

/-- `G` is **`n`-edge-colourable** if it has a proper edge colouring with `n` colours. -/
def EdgeColorable (n : ℕ) : Prop :=
  ∃ c : G.EdgeLabeling (Fin n), G.IsProperEdgeColoring c

/-- The **chromatic index** `χ'(G)`: the least number of colours in a proper edge colouring. -/
noncomputable def chromaticIndex : ℕ :=
  sInf {n | G.EdgeColorable n}

/-- Any injective edge labelling is a proper edge colouring. -/
theorem isProperEdgeColoring_of_injective {α : Type*} {c : G.EdgeLabeling α}
    (hc : Function.Injective c) : G.IsProperEdgeColoring c :=
  fun _ _ hef _ => hc.ne hef

/-- Give each edge its own colour. -/
theorem edgeColorable_card_edgeFinset [Fintype G.edgeSet] : G.EdgeColorable G.edgeFinset.card := by
  rw [edgeFinset_card]
  refine ⟨fun e => Fintype.equivFin G.edgeSet e, G.isProperEdgeColoring_of_injective ?_⟩
  exact (Fintype.equivFin G.edgeSet).injective

/-- The chromatic index is at most the number of edges. -/
theorem chromaticIndex_le_card_edgeFinset [Fintype G.edgeSet] :
    G.chromaticIndex ≤ G.edgeFinset.card :=
  Nat.sInf_le G.edgeColorable_card_edgeFinset

/-- An edgeless graph needs zero colours, even when it has vertices. -/
@[simp] theorem chromaticIndex_bot : (⊥ : SimpleGraph V).chromaticIndex = 0 := by
  simpa using (⊥ : SimpleGraph V).chromaticIndex_le_card_edgeFinset

/-- A finite simple graph `G` is **edge-chromatic critical** (also called `Δ`-critical) if it is
connected, has chromatic index `χ'(G) = Δ(G) + 1` (i.e., is Class 2), and deleting any single
edge strictly lowers its chromatic index. -/
def IsEdgeChromaticCritical [Fintype V] [DecidableEq V] [DecidableRel G.Adj] : Prop :=
  G.Connected ∧
  G.chromaticIndex = G.maxDegree + 1 ∧
  ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticIndex < G.chromaticIndex

/-- The edgeless graph is never edge-chromatic critical, since its chromatic index is `0`. -/
theorem not_isEdgeChromaticCritical_bot [Fintype V] [DecidableEq V] :
    ¬ (⊥ : SimpleGraph V).IsEdgeChromaticCritical := by
  rintro ⟨_, hchi, _⟩
  simp at hchi

/-- In `K₃`, any two edges share a vertex, so every proper edge colouring is injective and
hence `χ'(K₃) = 3`. -/
lemma chromaticIndex_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).chromaticIndex = 3 := by
  have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hle : (⊤ : SimpleGraph (Fin 3)).chromaticIndex ≤ 3 := by
    rw [← hcard]
    exact (⊤ : SimpleGraph (Fin 3)).chromaticIndex_le_card_edgeFinset
  have hge : 3 ≤ (⊤ : SimpleGraph (Fin 3)).chromaticIndex := by
    have hcol : (⊤ : SimpleGraph (Fin 3)).EdgeColorable 3 := by
      rw [← hcard]
      exact (⊤ : SimpleGraph (Fin 3)).edgeColorable_card_edgeFinset
    refine le_csInf ⟨3, hcol⟩ ?_
    rintro n ⟨c, hc⟩
    have hpair : ∀ e1 f1 : Sym2 (Fin 3),
        ¬ e1.IsDiag → ¬ f1.IsDiag → EdgesAdjacent e1 f1 := by
      intro e1 f1
      refine Sym2.inductionOn₂ e1 f1 fun a b c d hab hcd => ?_
      simp at hab hcd
      by_cases hac : a = c
      · exact ⟨a, by simp, by simp [hac]⟩
      · by_cases had : a = d
        · exact ⟨a, by simp, by simp [had]⟩
        · by_cases hbc : b = c
          · exact ⟨b, by simp, by simp [hbc]⟩
          · have hbd : b = d := by omega
            exact ⟨b, by simp, by simp [hbd]⟩
    have hinj : Function.Injective c := by
      intro e f hcef
      by_contra hef
      exact hc e f hef
        (hpair e.val f.val ((⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet e.property)
          ((⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet f.property)) hcef
    have hle_card := Fintype.card_le_of_injective c hinj
    rw [Fintype.card_fin, ← SimpleGraph.edgeFinset_card, hcard] at hle_card
    exact hle_card
  omega

/-- The triangle `K₃` is edge-chromatic critical, showing that `IsEdgeChromaticCritical` is
non-vacuous. -/
theorem isEdgeChromaticCritical_completeGraph_fin_three :
    (⊤ : SimpleGraph (Fin 3)).IsEdgeChromaticCritical := by
  refine ⟨?_, ?_, ?_⟩
  · refine SimpleGraph.Connected.mk fun u v => ?_
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · exact SimpleGraph.Adj.reachable h
  · have hdeg : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by decide
    rw [chromaticIndex_completeGraph_fin_three, hdeg]
  · intro e he
    rw [chromaticIndex_completeGraph_fin_three]
    have hsub : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).edgeFinset.card ≤ 2 := by
      have hlt : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).edgeFinset.card <
          (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by
        refine Finset.card_lt_card ⟨fun x hx => ?_, ?_⟩
        · rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hx
          exact SimpleGraph.mem_edgeFinset.mpr hx.1
        · intro hsub
          have hmem : e ∈ ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).edgeFinset :=
            hsub (SimpleGraph.mem_edgeFinset.mpr he)
          rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hmem
          exact hmem.2 (Set.mem_singleton e)
      have hcard : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
      omega
    exact lt_of_le_of_lt
      (((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).chromaticIndex_le_card_edgeFinset.trans hsub)
      (by omega)

end SimpleGraph
