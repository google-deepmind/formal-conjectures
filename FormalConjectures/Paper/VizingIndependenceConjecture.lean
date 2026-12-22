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
# Vizing's independence number conjecture (1965)

*References:*
* [Vi65] Vizing, V. G. (1965). "Critical graphs with given chromatic class."
  *Diskret. Analiz* 5, pp. 9--17.
* [Vi68] Vizing, V. G. (1968). "Some unsolved problems in graph theory."
  *Russian Math. Surveys* 23, pp. 125--141.
* [St19] Steffen, E. (2019). "Approximating Vizing's independence number conjecture."
  *Australas. J. Combin.* 75, pp. 265--271.
  [arXiv:1609.00808](https://arxiv.org/abs/1609.00808)
-/

@[expose] public section

open SimpleGraph Finset

namespace VizingIndependenceConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph `G` is **edge-chromatic critical** (also called `Δ`-critical) if it is
connected, has chromatic index `χ'(G) = Δ(G) + 1` (i.e., is Class 2), and deleting any single
edge strictly lowers its chromatic index. -/
def IsEdgeChromaticCritical (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧
  G.chromaticIndex = G.maxDegree + 1 ∧
  ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticIndex < G.chromaticIndex

/--
**Vizing's independence number conjecture (1965).**

Every edge-chromatic critical finite simple graph $G$ on $n$ vertices has independence number
at most $n / 2$, i.e., $2 \alpha(G) \le |V(G)|$.

*References:* [Vi65], [Vi68], [St19].
-/
@[category research open, AMS 5]
theorem vizing_independence_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeChromaticCritical G → 2 * G.indepNum ≤ Fintype.card V := by
  sorry

omit [DecidableEq V] in
/-- The edgeless graph is never edge-chromatic critical, since its chromatic index is `0`. -/
@[category test, AMS 5]
theorem not_isEdgeChromaticCritical_bot :
    ¬ IsEdgeChromaticCritical (⊥ : SimpleGraph V) := by
  rintro ⟨_, hchi, _⟩
  simp at hchi

/-- In `K₃`, any two edges share a vertex, so every proper edge colouring is injective and
hence `χ'(K₃) = 3`. -/
@[category API, AMS 5]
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
      exact hc e f hef (hpair e.val f.val ((⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet e.property)
        ((⊤ : SimpleGraph (Fin 3)).not_isDiag_of_mem_edgeSet f.property)) hcef
    have hle_card := Fintype.card_le_of_injective c hinj
    rw [Fintype.card_fin, ← SimpleGraph.edgeFinset_card, hcard] at hle_card
    exact hle_card
  omega

/-- The triangle `K₃` is edge-chromatic critical, showing that `IsEdgeChromaticCritical` is
non-vacuous. -/
@[category test, AMS 5]
theorem isEdgeChromaticCritical_completeGraph_fin_three :
    IsEdgeChromaticCritical (⊤ : SimpleGraph (Fin 3)) := by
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

omit [DecidableEq V] in
/-- For any complete graph on at least two vertices, `α(Kₙ) = 1`, so `2 * α(Kₙ) ≤ n`. -/
@[category test, AMS 5]
theorem two_mul_indepNum_le_card_completeGraph (hcard : 2 ≤ Fintype.card V) :
    2 * (⊤ : SimpleGraph V).indepNum ≤ Fintype.card V := by
  have hindep : (⊤ : SimpleGraph V).indepNum ≤ 1 := by
    obtain ⟨s, hs⟩ := (⊤ : SimpleGraph V).exists_isNIndepSet_indepNum
    rw [← hs.2]
    refine Finset.card_le_one.mpr fun a ha b hb => ?_
    by_contra hab
    exact hs.1 ha hb hab hab
  omega

/-- Vizing's independence number conjecture holds for `K₃`. -/
@[category test, AMS 5]
theorem vizing_independence_completeGraph_fin_three :
    2 * (⊤ : SimpleGraph (Fin 3)).indepNum ≤ Fintype.card (Fin 3) :=
  two_mul_indepNum_le_card_completeGraph (by decide)

end VizingIndependenceConjecture
