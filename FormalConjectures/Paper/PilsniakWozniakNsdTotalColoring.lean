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
# The Pilśniak–Woźniak neighbour-sum-distinguishing total coloring conjecture

A proper total coloring colors vertices and edges so that adjacent vertices, incident edges,
and each edge with its endpoints receive different colors. The total color sum at a vertex is
the vertex color plus the colors of its incident edges. The coloring is neighbour-sum
distinguishing if adjacent vertices have different total color sums.

Pilśniak and Woźniak conjectured that every finite simple graph has such a coloring with at
most $\Delta + 3$ colors. Loeb, Przybyło, and Tang proved the asymptotic bound
$\Delta(1 + o(1))$. The exact bound $\Delta + 3$ remains open in general.

MSC: 05C15.

*References:*
* M. Pilśniak and M. Woźniak, *On the total-neighbour-distinguishing index by sums*,
  Graphs Combin. **31** (2015), 771–782.
* S. Loeb, J. Przybyło, and Y. Tang, *Asymptotically optimal neighbour sum distinguishing
  total colourings of graphs*, Discrete Math. **340** (2017), 58–62.
  [arXiv:1507.07573](https://arxiv.org/abs/1507.07573)
-/

@[expose] public section

open Finset SimpleGraph

namespace PilsniakWozniakNsdTotalColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge of `G` underlying an incident edge. -/
@[category API, AMS 5]
def incidentEdge (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (e : {e // e ∈ G.incidenceFinset v}) : G.edgeSet :=
  ⟨e.1, G.incidenceSet_subset v ((mem_incidenceFinset (G := G)).1 e.2)⟩

/-- The total color sum at `v`. A value in `Fin k` represents the color `(c _).val + 1`. -/
@[category API, AMS 5]
def totalColorSum (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : V ⊕ G.edgeSet → Fin k) (v : V) : ℕ :=
  (c (Sum.inl v)).val + 1 +
    ∑ e ∈ (G.incidenceFinset v).attach, ((c (Sum.inr (incidentEdge G v e))).val + 1)

/-- A proper total `k`-coloring whose total color sums distinguish adjacent vertices. -/
@[category API, AMS 5]
def IsNSDTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (c : V ⊕ G.edgeSet → Fin k) : Prop :=
  G.IsTotalColoring c ∧ ∀ u v, G.Adj u v → totalColorSum G c u ≠ totalColorSum G c v

/-- `G` has a neighbour-sum-distinguishing proper total coloring with `k` colors. -/
@[category API, AMS 5]
def HasNSDTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin k, IsNSDTotalColoring G k c

/--
**The Pilśniak–Woźniak conjecture (2015).**

Every finite simple graph has a neighbour-sum-distinguishing proper total coloring with at
most $\Delta + 3$ colors.
-/
@[category research open, AMS 5]
theorem pilsniak_wozniak_nsd_total_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasNSDTotalColoring G (G.maxDegree + 3) := by
  sorry

omit [DecidableEq V] in
/-- NSD total colorability is monotone in the number of colors. -/
@[category test, AMS 5]
theorem hasNSDTotalColoring_mono {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hkm : k ≤ m) (h : HasNSDTotalColoring G k) :
    HasNSDTotalColoring G m := by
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
  · intro u v huv
    have hsum : ∀ w, totalColorSum G c' w = totalColorSum G c w := by
      intro w
      simp [totalColorSum, c', Fin.val_castLE]
    simpa [hsum] using hc.2 u v huv

/-- A proper total coloring of a nonempty graph needs at least `Δ(G) + 1` colors. -/
@[category test, AMS 5]
theorem succ_maxDegree_le_of_isTotalColoring {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {k : ℕ} {c : V ⊕ G.edgeSet → Fin k} (hc : G.IsTotalColoring c) :
    G.maxDegree + 1 ≤ k := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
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
  let colors : Finset (Fin k) :=
    insert (c (Sum.inl v)) ((univ : Finset {e // e ∈ G.incidenceFinset v}).image edgeColor)
  have hnot : c (Sum.inl v) ∉ (univ : Finset {e // e ∈ G.incidenceFinset v}).image edgeColor := by
    intro hmem
    obtain ⟨e, _, he⟩ := mem_image.mp hmem
    exact hc.2.2 v (incidentEdge G v e) ((mem_incidenceFinset (G := G)).1 e.2).2 he.symm
  have hcard : colors.card = G.degree v + 1 := by
    rw [card_insert_of_notMem hnot, card_image_of_injective _ hinj, card_univ, Fintype.card_coe,
      card_incidenceFinset_eq_degree]
  have hle : colors.card ≤ k := by
    simpa using card_le_univ colors
  omega

/-- An NSD total coloring of a nonempty graph needs at least `Δ(G) + 1` colors. -/
@[category test, AMS 5]
theorem succ_maxDegree_le_of_hasNSDTotalColoring {G : SimpleGraph V} [DecidableRel G.Adj]
    [Nonempty V] {k : ℕ} (h : HasNSDTotalColoring G k) :
    G.maxDegree + 1 ≤ k := by
  obtain ⟨c, hc⟩ := h
  exact succ_maxDegree_le_of_isTotalColoring hc.1

omit [DecidableEq V] in
/-- An edgeless graph on a nonempty vertex set has an NSD total coloring with one color. -/
@[category test, AMS 5]
theorem hasNSDTotalColoring_one_of_edgeless [Nonempty V] :
    HasNSDTotalColoring (⊥ : SimpleGraph V) 1 := by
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

/-- `K₂` has an NSD total coloring with three colors. -/
@[category test, AMS 5]
theorem hasNSDTotalColoring_completeGraph_two :
    HasNSDTotalColoring (completeGraph (Fin 2)) 3 := by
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
    have hsum : ∀ w : Fin 2,
        totalColorSum (completeGraph (Fin 2)) completeGraphTwoColoring w =
          (completeGraphTwoColoring (Sum.inl w)).val + 1 + 3 := by
      intro w
      have hcard : ((completeGraph (Fin 2)).incidenceFinset w).attach.card = 1 := by
        simp [completeGraph_two_incidenceFinset]
      obtain ⟨e0, he0⟩ := card_eq_one.mp hcard
      rw [totalColorSum, he0, sum_singleton]
      simp [completeGraphTwoColoring]
    fin_cases u <;> fin_cases v <;> simp [completeGraph_eq_top] at huv <;>
      simp [hsum, completeGraphTwoColoring]

/-- `K₂` has no proper total coloring with two colors. -/
@[category test, AMS 5]
theorem not_hasNSDTotalColoring_completeGraph_two_two :
    ¬ HasNSDTotalColoring (completeGraph (Fin 2)) 2 := by
  rintro ⟨c, hc⟩
  let e : (completeGraph (Fin 2)).edgeSet := ⟨s(0, 1), by simp [completeGraph_eq_top]⟩
  have h01 : c (Sum.inl 0) ≠ c (Sum.inl 1) :=
    hc.1.1 0 1 (by simp [completeGraph_eq_top])
  have h0e : c (Sum.inl 0) ≠ c (Sum.inr e) :=
    hc.1.2.2 0 e (by simp [e])
  have h1e : c (Sum.inl 1) ≠ c (Sum.inr e) :=
    hc.1.2.2 1 e (by simp [e])
  have ha : (c (Sum.inl 0)).val < 2 := (c (Sum.inl 0)).isLt
  have hb : (c (Sum.inl 1)).val < 2 := (c (Sum.inl 1)).isLt
  have hd : (c (Sum.inr e)).val < 2 := (c (Sum.inr e)).isLt
  have hab : (c (Sum.inl 0)).val ≠ (c (Sum.inl 1)).val := fun h => h01 (Fin.ext h)
  have had : (c (Sum.inl 0)).val ≠ (c (Sum.inr e)).val := fun h => h0e (Fin.ext h)
  have hbd : (c (Sum.inl 1)).val ≠ (c (Sum.inr e)).val := fun h => h1e (Fin.ext h)
  omega

end PilsniakWozniakNsdTotalColoring
