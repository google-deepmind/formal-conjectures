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
# The adjacent vertex distinguishing total coloring conjecture

A proper total coloring colors vertices and edges so that adjacent vertices, incident edges,
and each edge with its endpoints receive different colors. The color set of a vertex is its
own color together with the colors of its incident edges. The coloring is adjacent vertex
distinguishing if adjacent vertices have different color sets.

Zhang, Chen, Li, Yao, Lu, and Wang conjectured that every finite simple graph has such a
coloring with at most $\Delta + 3$ colors. The sum-distinguishing conjecture of Pilśniak and
Woźniak would imply this statement, but the set-distinguishing bound remains open.

MSC: 05C15.

*References:*
* Z. Zhang, X. Chen, J. Li, B. Yao, X. Lu, and J. Wang,
  *On adjacent-vertex-distinguishing total coloring of graphs*,
  Sci. China Ser. A **48** (2005), 289–299.
* M. Pilśniak and M. Woźniak, *On the total-neighbour-distinguishing index by sums*,
  Graphs Combin. **31** (2015), 771–782.
-/

@[expose] public section

open Finset SimpleGraph

namespace AvdTotalColoringConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge of `G` underlying an incident edge. -/
@[category API, AMS 5]
def incidentEdge (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (e : {e // e ∈ G.incidenceFinset v}) : G.edgeSet :=
  ⟨e.1, G.incidenceSet_subset v ((mem_incidenceFinset (G := G)).1 e.2)⟩

/-- The color set of `v`: its vertex color together with the colors of its incident edges. -/
@[category API, AMS 5]
def totalColorSet (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : V ⊕ G.edgeSet → Fin k) (v : V) : Finset (Fin k) :=
  insert (c (Sum.inl v))
    ((G.incidenceFinset v).attach.image fun e => c (Sum.inr (incidentEdge G v e)))

/-- A proper total `k`-coloring whose color sets distinguish adjacent vertices. -/
@[category API, AMS 5]
def IsAVDTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (c : V ⊕ G.edgeSet → Fin k) : Prop :=
  G.IsTotalColoring c ∧ ∀ u v, G.Adj u v → totalColorSet G c u ≠ totalColorSet G c v

/-- `G` has an adjacent-vertex-distinguishing proper total coloring with `k` colors. -/
@[category API, AMS 5]
def HasAVDTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin k, IsAVDTotalColoring G k c

/--
**The adjacent vertex distinguishing total coloring conjecture
(Zhang–Chen–Li–Yao–Lu–Wang, 2005).**

Every finite simple graph has an adjacent-vertex-distinguishing proper total coloring with at
most $\Delta + 3$ colors.
-/
@[category research open, AMS 5]
theorem avd_total_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasAVDTotalColoring G (G.maxDegree + 3) := by
  sorry

omit [DecidableEq V] in
/-- AVD total colorability is monotone in the number of colors. -/
@[category test, AMS 5]
theorem hasAVDTotalColoring_mono {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hkm : k ≤ m) (h : HasAVDTotalColoring G k) :
    HasAVDTotalColoring G m := by
  obtain ⟨c, hc⟩ := h
  let c' : V ⊕ G.edgeSet → Fin m := fun x => Fin.castLE hkm (c x)
  refine ⟨c', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      exact (Fin.castLE_injective hkm).ne (hc.1.1 u v huv)
    · intro e f hef hadj
      exact (Fin.castLE_injective hkm).ne (hc.1.2.1 e f hef hadj)
    · intro v e hv
      exact (Fin.castLE_injective hkm).ne (hc.1.2.2 v e hv)
  · intro u v huv hsame
    apply hc.2 u v huv
    have himage : ∀ w,
        totalColorSet G c' w = (totalColorSet G c w).image (Fin.castLE hkm) := by
      intro w
      ext a
      simp [totalColorSet, c']
    exact image_injective (Fin.castLE_injective hkm) (by simpa [himage] using hsame)

/-- Under a proper total coloring, the color set of `v` has size `deg(v) + 1`. -/
@[category test, AMS 5]
theorem card_totalColorSet_eq_degree_succ {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : V ⊕ G.edgeSet → Fin k} (hc : G.IsTotalColoring c) (v : V) :
    (totalColorSet G c v).card = G.degree v + 1 := by
  let edgeColor : {e // e ∈ G.incidenceFinset v} → Fin k :=
    fun e => c (Sum.inr (incidentEdge G v e))
  have hinj : Function.Injective edgeColor := by
    intro e f hef
    by_contra hne
    have hne' : incidentEdge G v e ≠ incidentEdge G v f := by
      intro h
      exact hne (Subtype.ext (congrArg (fun x : G.edgeSet => (x : Sym2 V)) h))
    have hadj : ∃ w, w ∈ (incidentEdge G v e : Sym2 V) ∧ w ∈ (incidentEdge G v f : Sym2 V) :=
      ⟨v, ((mem_incidenceFinset (G := G)).1 e.2).2, ((mem_incidenceFinset (G := G)).1 f.2).2⟩
    exact hc.2.1 _ _ hne' hadj hef
  have hnot : c (Sum.inl v) ∉ (G.incidenceFinset v).attach.image edgeColor := by
    intro hmem
    obtain ⟨e, _, he⟩ := mem_image.mp hmem
    exact hc.2.2 v (incidentEdge G v e) ((mem_incidenceFinset (G := G)).1 e.2).2 he.symm
  rw [totalColorSet, card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_attach,
    card_incidenceFinset_eq_degree]

/-- A proper total coloring of a nonempty graph needs at least `Δ(G) + 1` colors. -/
@[category test, AMS 5]
theorem succ_maxDegree_le_of_isTotalColoring {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {k : ℕ} {c : V ⊕ G.edgeSet → Fin k} (hc : G.IsTotalColoring c) :
    G.maxDegree + 1 ≤ k := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hcard : (totalColorSet G c v).card = G.degree v + 1 :=
    card_totalColorSet_eq_degree_succ hc v
  have hle : (totalColorSet G c v).card ≤ k := by
    simpa using card_le_univ (totalColorSet G c v)
  omega

omit [DecidableEq V] in
/-- An edgeless graph on a nonempty vertex set has an AVD total coloring with one color. -/
@[category test, AMS 5]
theorem hasAVDTotalColoring_one_of_edgeless [Nonempty V] :
    HasAVDTotalColoring (⊥ : SimpleGraph V) 1 := by
  have hempty : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e => by
    have : (e : Sym2 V) ∈ (∅ : Set (Sym2 V)) := by
      simpa using e.2
    exact this.elim⟩
  refine ⟨fun _ => 0, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      simp at huv
    · intro e
      exact (hempty.false e).elim
    · intro v e
      exact (hempty.false e).elim
  · intro u v huv
    simp at huv

/-- The unique edge of `K₂`. -/
@[category API, AMS 5]
lemma completeGraph_two_edgeSet_eq (e : (completeGraph (Fin 2)).edgeSet) :
    (e : Sym2 (Fin 2)) = s(0, 1) := by
  rcases e with ⟨e, he⟩
  induction e with
  | h a b =>
    rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap

/-- The two endpoints of `K₂` are incident with the same unique edge. -/
@[category API, AMS 5]
lemma completeGraph_two_incidenceFinset (v : Fin 2) :
    (completeGraph (Fin 2)).incidenceFinset v = {s(0, 1)} := by
  ext e
  rw [mem_incidenceFinset, mem_singleton]
  constructor
  · intro ⟨he, hv⟩
    induction e with
    | h a b =>
      rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap
  · intro he
    subst he
    refine ⟨?_, ?_⟩
    · rw [mem_edgeSet, completeGraph_eq_top, top_adj]
      decide
    · fin_cases v <;> simp

/-- The total coloring of `K₂` with vertex colors `1`, `2` and edge color `3`. -/
@[category API, AMS 5]
def completeGraphTwoColoring :
    Fin 2 ⊕ (completeGraph (Fin 2)).edgeSet → Fin 3
  | Sum.inl v => if v = 0 then 0 else 1
  | Sum.inr _ => 2

/-- `K₂` has an AVD total coloring with three colors. -/
@[category test, AMS 5]
theorem hasAVDTotalColoring_completeGraph_two :
    HasAVDTotalColoring (completeGraph (Fin 2)) 3 := by
  refine ⟨completeGraphTwoColoring, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      fin_cases u <;> fin_cases v <;> simp [completeGraph_eq_top, completeGraphTwoColoring] at huv ⊢
    · intro e f hef _
      exact (hef (Subtype.ext ((completeGraph_two_edgeSet_eq e).trans
        (completeGraph_two_edgeSet_eq f).symm))).elim
    · intro v e _
      fin_cases v <;> simp [completeGraphTwoColoring]
  · intro u v huv
    have hset : ∀ w : Fin 2,
        totalColorSet (completeGraph (Fin 2)) completeGraphTwoColoring w =
          {completeGraphTwoColoring (Sum.inl w), 2} := by
      intro w
      have hcard : ((completeGraph (Fin 2)).incidenceFinset w).attach.card = 1 := by
        simp [completeGraph_two_incidenceFinset]
      obtain ⟨e0, he0⟩ := card_eq_one.mp hcard
      rw [totalColorSet, he0]
      simp [completeGraphTwoColoring]
    fin_cases u <;> fin_cases v
    · simp [completeGraph_eq_top] at huv
    · simp [hset, completeGraphTwoColoring]
      decide
    · simp [hset, completeGraphTwoColoring]
      decide
    · simp [completeGraph_eq_top] at huv

/-- `K₃` has no AVD total coloring with three colors. -/
@[category test, AMS 5]
theorem not_hasAVDTotalColoring_completeGraph_three_three :
    ¬ HasAVDTotalColoring (completeGraph (Fin 3)) 3 := by
  rintro ⟨c, hc⟩
  have hdeg : ∀ v : Fin 3, (completeGraph (Fin 3)).degree v = 2 := by
    intro v
    simp
  have hset : ∀ v : Fin 3, totalColorSet (completeGraph (Fin 3)) c v = univ := by
    intro v
    apply (card_eq_iff_eq_univ (s := totalColorSet (completeGraph (Fin 3)) c v)).1
    rw [card_totalColorSet_eq_degree_succ hc.1 v, hdeg v]
    simp
  exact hc.2 0 1 (by simp [completeGraph_eq_top]) (by simp [hset])

end AvdTotalColoringConjecture
