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
# Vizing's average degree conjecture (1968)

*References:*
* [Vi68] Vizing, V. G. (1968). "Some unsolved problems in graph theory."
  *Uspekhi Mat. Nauk* 23 (6), pp. 117--134; *Russian Math. Surveys* 23 (6), pp. 125--141.
* [Wo07] Woodall, D. R. (2007). "The average degree of an edge-chromatic critical graph II."
  *J. Graph Theory* 56 (3), pp. 194--218.
* [CZZ19] Cao, Y., Chen, G., Jing, G., Stiebitz, M., and Toft, B. (2019). "Graph edge coloring:
  a survey." *Graphs Combin.* 35, pp. 33--66.

By Vizing's theorem (1964), the chromatic index $\chi'(G)$ of any finite simple graph $G$ with
maximum degree $\Delta$ is either $\Delta$ (Class 1) or $\Delta + 1$ (Class 2). A connected
Class 2 graph $G$ is **edge-chromatic-critical** (or **$\Delta$-critical**) if deleting any
edge strictly lowers its chromatic index.

Vizing [Vi68] conjectured that every $\Delta$-critical graph $G$ on $n$ vertices has at least
$\frac{1}{2}(n(\Delta - 1) + 3)$ edges, i.e.,
$$2|E(G)| \ge (\Delta - 1)n + 3,$$
equivalently average degree $\bar{d}(G) \ge \Delta - 1 + \frac{3}{n}$. The conjecture is
sharp for $K_3$ and $K_5 - e$, and remains open in general.
-/

@[expose] public section

open SimpleGraph

namespace VizingAverageDegreeConjecture

/-- A finite simple graph `G` is **edge-chromatic-critical** (or **$\Delta$-critical**, where
$\Delta = G.\mathrm{maxDegree}$) if it is connected, has chromatic index
$\chi'(G) = \Delta + 1$, and deleting any edge strictly reduces its chromatic index. -/
def IsEdgeChromaticCritical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  G.Connected ∧
  G.chromaticIndex = G.maxDegree + 1 ∧
  ∀ e ∈ G.edgeSet, (G.deleteEdges {e}).chromaticIndex < G.chromaticIndex

/--
**Vizing's average degree conjecture (1968).**

Every edge-chromatic-critical finite simple graph $G$ on $n$ vertices with maximum degree
$\Delta$ satisfies
$$2|E(G)| \ge (\Delta - 1)n + 3.$$

*Reference:* [Vi68].
-/
@[category research open, AMS 5]
theorem vizing_average_degree_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsEdgeChromaticCritical G →
      (G.maxDegree - 1) * Fintype.card V + 3 ≤ 2 * G.edgeFinset.card := by
  sorry

/-- Every edge-chromatic-critical graph has at least one edge. -/
@[category API, AMS 5]
lemma edgeSet_nonempty_of_isEdgeChromaticCritical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsEdgeChromaticCritical G) :
    G.edgeSet.Nonempty := by
  by_contra h
  rw [Set.not_nonempty_iff_eq_empty] at h
  have hbot : G = ⊥ := by
    ext u v
    constructor
    · intro huv
      have : s(u, v) ∈ G.edgeSet := huv
      rw [h] at this
      exact this.elim
    · intro huv
      exact huv.elim
  have hχ : G.chromaticIndex = 0 := by rw [hbot]; exact SimpleGraph.chromaticIndex_bot
  have hχ' := hG.2.1
  omega

/-- Every edge-chromatic-critical graph has maximum degree at least $2$. -/
@[category test, AMS 5]
theorem two_le_maxDegree_of_isEdgeChromaticCritical {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (hG : IsEdgeChromaticCritical G) :
    2 ≤ G.maxDegree := by
  by_contra hlt
  push Not at hlt
  have hχ := hG.2.1
  interval_cases hΔ : G.maxDegree
  · obtain ⟨e, he⟩ := edgeSet_nonempty_of_isEdgeChromaticCritical G hG
    induction e using Sym2.ind with
    | _ u v =>
      have huv : G.Adj u v := he
      have hpos : 0 < G.degree u := by
        rw [← SimpleGraph.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, (G.mem_neighborFinset u v).mpr huv⟩
      have hle : G.degree u ≤ G.maxDegree := G.degree_le_maxDegree u
      omega
  · have hcol : G.EdgeColorable 1 := by
      refine ⟨fun _ => (0 : Fin 1), fun e f hef ⟨v, hve, hvf⟩ => ?_⟩
      exfalso
      rcases e with ⟨e, he⟩
      rcases f with ⟨f, hf⟩
      have hne : e ≠ f := fun h => hef (Subtype.ext h)
      induction e using Sym2.ind with
      | _ a b =>
        induction f using Sym2.ind with
        | _ c d =>
          have hab : G.Adj a b := he
          have hcd : G.Adj c d := hf
          have he_mem : v = a ∨ v = b := by simpa using hve
          have hf_mem : v = c ∨ v = d := by simpa using hvf
          have hdeg_ge : 2 ≤ G.degree v := by
            rw [← SimpleGraph.card_neighborFinset_eq_degree]
            rcases he_mem with rfl | rfl <;> rcases hf_mem with rfl | rfl
            · have hbd : b ≠ d := fun h => hne (by subst h; rfl)
              exact Finset.one_lt_card.mpr ⟨b, (G.mem_neighborFinset v b).mpr hab,
                d, (G.mem_neighborFinset v d).mpr hcd, hbd⟩
            · have hbc : b ≠ c := fun h => hne (by subst h; rw [Sym2.eq_swap])
              exact Finset.one_lt_card.mpr ⟨b, (G.mem_neighborFinset v b).mpr hab,
                c, (G.mem_neighborFinset v c).mpr hcd.symm, hbc⟩
            · have had : a ≠ d := fun h => hne (by subst h; rw [Sym2.eq_swap])
              exact Finset.one_lt_card.mpr ⟨a, (G.mem_neighborFinset v a).mpr hab.symm,
                d, (G.mem_neighborFinset v d).mpr hcd, had⟩
            · have hac : a ≠ c := fun h => hne (by subst h; rfl)
              exact Finset.one_lt_card.mpr ⟨a, (G.mem_neighborFinset v a).mpr hab.symm,
                c, (G.mem_neighborFinset v c).mpr hcd.symm, hac⟩
          have hle : G.degree v ≤ G.maxDegree := G.degree_le_maxDegree v
          omega
    have hle1 : G.chromaticIndex ≤ 1 := Nat.sInf_le hcol
    omega

/-- $K_2$ is not edge-chromatic-critical (it has $\Delta = 1$ and $\chi'(K_2) = 1$). -/
@[category test, AMS 5]
theorem not_isEdgeChromaticCritical_top_fin2 :
    ¬ IsEdgeChromaticCritical (⊤ : SimpleGraph (Fin 2)) := by
  intro h
  have h2 := two_le_maxDegree_of_isEdgeChromaticCritical (⊤ : SimpleGraph (Fin 2)) h
  have hΔ : (⊤ : SimpleGraph (Fin 2)).maxDegree = 1 := by decide
  omega

/-- $K_3$ is edge-chromatic-critical (with $\Delta = 2$ and $\chi'(K_3) = 3$). -/
@[category test, AMS 5]
theorem isEdgeChromaticCritical_top_fin3 :
    IsEdgeChromaticCritical (⊤ : SimpleGraph (Fin 3)) := by
  have hΔ : (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 := by decide
  have hcardE : (⊤ : SimpleGraph (Fin 3)).edgeFinset.card = 3 := by decide
  have hχ : (⊤ : SimpleGraph (Fin 3)).chromaticIndex = 3 := by
    apply le_antisymm
    · calc (⊤ : SimpleGraph (Fin 3)).chromaticIndex
          ≤ (⊤ : SimpleGraph (Fin 3)).edgeFinset.card :=
            SimpleGraph.chromaticIndex_le_card_edgeFinset _
        _ = 3 := hcardE
    · refine le_csInf ⟨3, by rw [← hcardE]; exact SimpleGraph.edgeColorable_card_edgeFinset _⟩ ?_
      rintro n ⟨c, hc⟩
      have hinj : Function.Injective c := by
        intro e f hcef
        by_contra hne
        have hadj : SimpleGraph.EdgesAdjacent e.val f.val := by
          rcases e with ⟨e, he⟩
          rcases f with ⟨f, hf⟩
          induction e using Sym2.ind with
          | _ a b =>
            induction f using Sym2.ind with
            | _ x y =>
              have hab : a ≠ b := he
              have hxy : x ≠ y := hf
              have hpig : a = x ∨ a = y ∨ b = x ∨ b = y := by
                have ha := a.isLt; have hb := b.isLt; have hx := x.isLt; have hy := y.isLt
                have hne1 : a.val ≠ b.val := fun h => hab (Fin.ext h)
                have hne2 : x.val ≠ y.val := fun h => hxy (Fin.ext h)
                by_cases h1 : a = x
                · exact Or.inl h1
                · by_cases h2 : a = y
                  · exact Or.inr (Or.inl h2)
                  · by_cases h3 : b = x
                    · exact Or.inr (Or.inr (Or.inl h3))
                    · exact Or.inr (Or.inr (Or.inr (Fin.ext (by
                        have : a.val ≠ x.val := fun h => h1 (Fin.ext h)
                        have : a.val ≠ y.val := fun h => h2 (Fin.ext h)
                        have : b.val ≠ x.val := fun h => h3 (Fin.ext h)
                        omega))))
              rcases hpig with rfl | rfl | rfl | rfl
              · exact ⟨a, by simp, by simp⟩
              · exact ⟨a, by simp, by simp⟩
              · exact ⟨b, by simp, by simp⟩
              · exact ⟨b, by simp, by simp⟩
        exact hc e f hne hadj hcef
      have hle := Fintype.card_le_of_injective c hinj
      have hcard_set : Fintype.card (⊤ : SimpleGraph (Fin 3)).edgeSet = 3 := by
        rw [← SimpleGraph.edgeFinset_card]
        exact hcardE
      rw [hcard_set, Fintype.card_fin] at hle
      exact hle
  refine ⟨?_, ?_, ?_⟩
  · refine ⟨fun u v => ?_⟩
    by_cases h : u = v
    · subst h; exact Reachable.refl u
    · exact Adj.reachable h
  · rw [hχ, hΔ]
  · intro e he
    rw [hχ]
    have hcard_del : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).edgeFinset.card ≤ 2 := by
      have hsub : ((⊤ : SimpleGraph (Fin 3)).deleteEdges {e}).edgeFinset ⊆
          (⊤ : SimpleGraph (Fin 3)).edgeFinset.erase e := by
        intro f hf
        rw [Finset.mem_erase, SimpleGraph.mem_edgeFinset]
        rw [SimpleGraph.mem_edgeFinset, SimpleGraph.edgeSet_deleteEdges] at hf
        exact ⟨by simpa using hf.2, hf.1⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem (SimpleGraph.mem_edgeFinset.mpr he), hcardE] at hle
      exact hle
    exact lt_of_le_of_lt (SimpleGraph.chromaticIndex_le_card_edgeFinset _) (by omega)

/-- Sharpness check: $K_3$ achieves exact equality in Vizing's average degree bound
$(\Delta - 1)n + 3 = 2|E|$ (both sides equal $6$). -/
@[category test, AMS 5]
theorem vizing_bound_eq_top_fin3 :
    ((⊤ : SimpleGraph (Fin 3)).maxDegree - 1) * Fintype.card (Fin 3) + 3 =
      2 * (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by
  decide

end VizingAverageDegreeConjecture
