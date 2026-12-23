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
# The neighbour-sum-distinguishing edge coloring conjecture

A proper edge coloring with colors $\{1, \dots, k\}$ is neighbour-sum distinguishing if
adjacent vertices receive different sums of incident colors. Flandrin, Marczyk, Przybyło,
Saclé, and Woźniak conjectured that every connected graph on at least three vertices, other
than $C_5$, has such a coloring with at most $\Delta + 2$ colors. The cycle $C_5$ needs
$5 = \Delta + 3$ colors.

General upper bounds of the form $\Delta + C$ are known. The bound $\Delta + 2$ remains open.

MSC: 05C15.

*References:*
* E. Flandrin, A. Marczyk, J. Przybyło, J.-F. Saclé, and M. Woźniak,
  *Neighbour sum distinguishing index*, Graphs Combin. **29** (2013), 1329–1336.
-/

@[expose] public section

open Finset SimpleGraph

namespace NeighborSumDistinguishingEdgeColoring

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge of `G` underlying an incident edge. -/
@[category API, AMS 5]
def incidentEdge (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (e : {e // e ∈ G.incidenceFinset v}) : G.edgeSet :=
  ⟨e.1, G.incidenceSet_subset v ((mem_incidenceFinset (G := G)).1 e.2)⟩

/-- The sum of incident colors at `v`. The value of `c` in `Fin k` represents the color
`(c e).val + 1`, so the palette is `{1, …, k}`. -/
@[category API, AMS 5]
def colorSum (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (c : G.EdgeLabeling (Fin k)) (v : V) : ℕ :=
  ∑ e ∈ (G.incidenceFinset v).attach, ((c (incidentEdge G v e)).val + 1)

/-- A proper edge coloring with colors `{1, …, k}` whose incident sums distinguish neighbours. -/
@[category API, AMS 5]
def IsNSDEdgeColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (c : G.EdgeLabeling (Fin k)) : Prop :=
  G.IsProperEdgeColoring c ∧ ∀ u v, G.Adj u v → colorSum G c u ≠ colorSum G c v

/--
**The neighbour-sum-distinguishing edge coloring conjecture
(Flandrin–Marczyk–Przybyło–Saclé–Woźniak, 2013).**

Every connected finite simple graph on at least three vertices, other than $C_5$, has a
neighbour-sum-distinguishing proper edge coloring with at most $\Delta + 2$ colors.
-/
@[category research open, AMS 5]
theorem nsd_edge_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → 3 ≤ Fintype.card V → ¬ Nonempty (G ≃g cycleGraph 5) →
        ∃ c : G.EdgeLabeling (Fin (G.maxDegree + 2)), IsNSDEdgeColoring G (G.maxDegree + 2) c := by
  sorry

/-- Under a proper edge coloring, the incident colors of a vertex are distinct. -/
@[category API, AMS 5]
lemma incident_colors_injective {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : G.EdgeLabeling (Fin k)} (hc : G.IsProperEdgeColoring c) (v : V) :
    Function.Injective fun e : {e // e ∈ G.incidenceFinset v} => c (incidentEdge G v e) := by
  intro e f hef
  by_contra hne
  have hadj : EdgesAdjacent e.1 f.1 :=
    ⟨v, ((mem_incidenceFinset (G := G)).1 e.2).2, ((mem_incidenceFinset (G := G)).1 f.2).2⟩
  have hne' : incidentEdge G v e ≠ incidentEdge G v f := by
    intro h
    exact hne (Subtype.ext (congrArg (fun x : G.edgeSet => (x : Sym2 V)) h))
  exact hc _ _ hne' hadj hef

/-- An NSD coloring with `k` colors needs at least `Δ(G)` colors. -/
@[category test, AMS 5]
theorem maxDegree_le_of_isNSDEdgeColoring {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : G.EdgeLabeling (Fin k)} (hc : IsNSDEdgeColoring G k c) :
    G.maxDegree ≤ k := by
  cases isEmpty_or_nonempty V with
  | inl _ =>
    have : G.maxDegree = 0 := maxDegree_of_subsingleton (G := G)
    omega
  | inr _ =>
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    let colors := (univ : Finset {e // e ∈ G.incidenceFinset v}).image
      fun e => c (incidentEdge G v e)
    have hcard : colors.card = G.degree v := by
      rw [card_image_of_injective _ (incident_colors_injective hc.1 v), card_univ,
        Fintype.card_coe, card_incidenceFinset_eq_degree]
    have hle : colors.card ≤ k := by
      simpa using card_le_univ colors
    omega

omit [DecidableEq V] in
/-- NSD colorability is monotone in the number of colors. -/
@[category test, AMS 5]
theorem isNSDEdgeColoring_mono {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hkm : k ≤ m) {c : G.EdgeLabeling (Fin k)} (hc : IsNSDEdgeColoring G k c) :
    ∃ c' : G.EdgeLabeling (Fin m), IsNSDEdgeColoring G m c' := by
  let c' : G.EdgeLabeling (Fin m) := fun e => Fin.castLE hkm (c e)
  refine ⟨c', ?_, ?_⟩
  · intro e f hef hadj
    exact (Fin.castLE_injective hkm).ne (hc.1 e f hef hadj)
  · intro u v huv
    have hsum : ∀ w, colorSum G c' w = colorSum G c w := by
      intro w
      simp [colorSum, c', Fin.val_castLE]
    simpa [hsum] using hc.2 u v huv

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

/-- `K₂` has no neighbour-sum-distinguishing edge coloring. -/
@[category test, AMS 5]
theorem not_isNSDEdgeColoring_completeGraph_two {k : ℕ}
    (c : (completeGraph (Fin 2)).EdgeLabeling (Fin k)) :
    ¬ IsNSDEdgeColoring (completeGraph (Fin 2)) k c := by
  intro hc
  have hsum : ∀ v : Fin 2,
      colorSum (completeGraph (Fin 2)) c v =
        (c ⟨s(0, 1), by simp [completeGraph_eq_top]⟩).val + 1 := by
    intro v
    have hcard : ((completeGraph (Fin 2)).incidenceFinset v).attach.card = 1 := by
      simp [completeGraph_two_incidenceFinset]
    obtain ⟨e0, he0⟩ := card_eq_one.mp hcard
    have he0eq : e0.1 = s(0, 1) := by
      have := e0.2
      simpa [completeGraph_two_incidenceFinset] using this
    rw [colorSum, he0, sum_singleton]
    simp [incidentEdge, he0eq]
  exact hc.2 0 1 (by simp [completeGraph_eq_top]) (by simp [hsum])

/-- An edgeless graph has a neighbour-sum-distinguishing coloring with zero colors. -/
@[category test, AMS 5]
theorem isNSDEdgeColoring_bot (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ c : (⊥ : SimpleGraph V).EdgeLabeling (Fin 0),
      IsNSDEdgeColoring (⊥ : SimpleGraph V) 0 c := by
  have hempty : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e => by
    have : (e : Sym2 V) ∈ (∅ : Set (Sym2 V)) := by
      simpa using e.2
    exact this.elim⟩
  refine ⟨fun e => (hempty.false e).elim, ?_, ?_⟩
  · intro e
    exact (hempty.false e).elim
  · intro u v huv
    simp at huv

/-- Every edge of `K₃` is one of the three pairs. -/
@[category API, AMS 5]
lemma completeGraph_three_edge (e : (completeGraph (Fin 3)).edgeSet) :
    e.1 = s(0, 1) ∨ e.1 = s(0, 2) ∨ e.1 = s(1, 2) := by
  rcases e with ⟨e, he⟩
  induction e with
  | h a b =>
    fin_cases a <;> fin_cases b
    · simp [completeGraph_eq_top] at he
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl Sym2.eq_swap
    · simp [completeGraph_eq_top] at he
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · simp [completeGraph_eq_top] at he

/-- The rainbow coloring of `K₃`, with `Fin` values representing colors `1`, `2`, and `3`. -/
@[category API, AMS 5]
def triangleColoring : (completeGraph (Fin 3)).EdgeLabeling (Fin 3) := fun e =>
  if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else 2

/-- The rainbow coloring of `K₃` is proper. -/
@[category API, AMS 5]
lemma triangleColoring_proper :
    (completeGraph (Fin 3)).IsProperEdgeColoring triangleColoring := by
  intro e f hef _
  rcases completeGraph_three_edge e with he | he | he <;>
    rcases completeGraph_three_edge f with hf | hf | hf
  · exact (hef (Subtype.ext (he.trans hf.symm))).elim
  · simp [triangleColoring, he, hf]
  · simp [triangleColoring, he, hf]
  · simp [triangleColoring, he, hf]
  · exact (hef (Subtype.ext (he.trans hf.symm))).elim
  · simp [triangleColoring, he, hf]
  · simp [triangleColoring, he, hf]
  · simp [triangleColoring, he, hf]
  · exact (hef (Subtype.ext (he.trans hf.symm))).elim

/-- `K₃` has a neighbour-sum-distinguishing edge coloring with three colors. -/
@[category test, AMS 5]
theorem isNSDEdgeColoring_completeGraph_three :
    IsNSDEdgeColoring (completeGraph (Fin 3)) 3 triangleColoring := by
  refine ⟨triangleColoring_proper, ?_⟩
  have h0 : (completeGraph (Fin 3)).incidenceFinset 0 = {s(0, 1), s(0, 2)} := by decide
  have h1 : (completeGraph (Fin 3)).incidenceFinset 1 = {s(0, 1), s(1, 2)} := by decide
  have h2 : (completeGraph (Fin 3)).incidenceFinset 2 = {s(0, 2), s(1, 2)} := by decide
  have hs0 : colorSum (completeGraph (Fin 3)) triangleColoring 0 = 3 := by
    simp [colorSum, triangleColoring, incidentEdge]
    decide
  have hs1 : colorSum (completeGraph (Fin 3)) triangleColoring 1 = 4 := by
    simp [colorSum, triangleColoring, incidentEdge]
    decide
  have hs2 : colorSum (completeGraph (Fin 3)) triangleColoring 2 = 5 := by
    simp [colorSum, triangleColoring, incidentEdge]
    decide
  intro u v huv
  fin_cases u <;> fin_cases v <;> simp [completeGraph_eq_top] at huv <;>
    simp [hs0, hs1, hs2]

end NeighborSumDistinguishingEdgeColoring
