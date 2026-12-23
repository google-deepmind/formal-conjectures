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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Order.Lattice.Nat
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.Linarith

@[expose] public section

/-!
# Total colourings

A *total colouring* of a simple graph `G` colours both its vertices and its edges so that
adjacent vertices, incident edges, and each vertex with its incident edges all receive distinct
colours. This file defines `SimpleGraph.IsTotalColoring`, `SimpleGraph.TotalColorable` and the
*total chromatic number* `SimpleGraph.totalChromaticNumber`, and proves the trivial upper bound
`|V| + |E|`.
-/

namespace SimpleGraph

variable {V : Type*} (G : SimpleGraph V)

/-- A function `c` on the vertices and edges of `G` (an element of `V ⊕ G.edgeSet`) is a
**total colouring** if adjacent vertices, incident (distinct) edges, and each vertex together
with its incident edges receive different colours. -/
def IsTotalColoring {ι : Type*} (c : V ⊕ G.edgeSet → ι) : Prop :=
  (∀ u v, G.Adj u v → c (Sum.inl u) ≠ c (Sum.inl v)) ∧
  (∀ e f : G.edgeSet, e ≠ f → (∃ v, v ∈ (e : Sym2 V) ∧ v ∈ (f : Sym2 V)) →
    c (Sum.inr e) ≠ c (Sum.inr f)) ∧
  (∀ (v : V) (e : G.edgeSet), v ∈ (e : Sym2 V) → c (Sum.inl v) ≠ c (Sum.inr e))

/-- `G` is **totally `n`-colourable** if it has a total colouring with `n` colours. -/
def TotalColorable (n : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin n, G.IsTotalColoring c

/-- The **total chromatic number** `χ''(G)`: the least number of colours in a total colouring. -/
noncomputable def totalChromaticNumber : ℕ :=
  sInf {n | G.TotalColorable n}

/-- Any injective colouring of `V ⊕ G.edgeSet` is a total colouring. -/
theorem isTotalColoring_of_injective {ι : Type*} {c : V ⊕ G.edgeSet → ι}
    (hc : Function.Injective c) : G.IsTotalColoring c :=
  ⟨fun _ _ huv h => G.ne_of_adj huv (Sum.inl_injective (hc h)),
    fun _ _ hef _ h => hef (Sum.inr_injective (hc h)),
    fun _ _ _ h => Sum.inl_ne_inr (hc h)⟩

variable [Fintype V] [DecidableRel G.Adj]

/-- Colouring every vertex and edge differently is a total colouring, so `G` is totally
`|V| + |E|`-colourable. -/
theorem totalColorable_card_add_card :
    G.TotalColorable (Fintype.card V + Fintype.card G.edgeSet) :=
  ⟨fun x => (Fintype.equivFin (V ⊕ G.edgeSet) x).cast (Fintype.card_sum ..),
    G.isTotalColoring_of_injective fun _ _ h =>
      (Fintype.equivFin _).injective (Fin.cast_injective _ h)⟩

/-- The trivial upper bound `χ''(G) ≤ |V| + |E|`. -/
theorem totalChromaticNumber_le_card_add_card :
    G.totalChromaticNumber ≤ Fintype.card V + Fintype.card G.edgeSet :=
  Nat.sInf_le G.totalColorable_card_add_card

variable [DecidableEq V]

/-- The edge of `G` underlying an incident edge. -/
def incidentEdge (v : V) (e : {e // e ∈ G.incidenceFinset v}) : G.edgeSet :=
  ⟨e.1, G.incidenceSet_subset v ((mem_incidenceFinset (G := G)).1 e.2)⟩

/-- The color set of `v` under a total coloring: its vertex color together with the colors of its
incident edges. -/
def totalColorSet {ι : Type*} [DecidableEq ι] (c : V ⊕ G.edgeSet → ι) (v : V) : Finset ι :=
  insert (c (Sum.inl v))
    ((G.incidenceFinset v).attach.image fun e => c (Sum.inr (G.incidentEdge v e)))

/-- Under a proper total coloring, the color set of `v` has size `deg(v) + 1`. -/
theorem card_totalColorSet_eq_degree_succ {ι : Type*} [DecidableEq ι]
    {c : V ⊕ G.edgeSet → ι} (hc : G.IsTotalColoring c) (v : V) :
    (G.totalColorSet c v).card = G.degree v + 1 := by
  let edgeColor : {e // e ∈ G.incidenceFinset v} → ι :=
    fun e => c (Sum.inr (G.incidentEdge v e))
  have hinj : Function.Injective edgeColor := by
    intro e f hef
    by_contra hne
    have hne' : G.incidentEdge v e ≠ G.incidentEdge v f := by
      intro h
      exact hne (Subtype.ext (congrArg (fun x : G.edgeSet => (x : Sym2 V)) h))
    have hadj : ∃ w, w ∈ (G.incidentEdge v e : Sym2 V) ∧ w ∈ (G.incidentEdge v f : Sym2 V) :=
      ⟨v, ((mem_incidenceFinset (G := G)).1 e.2).2, ((mem_incidenceFinset (G := G)).1 f.2).2⟩
    exact hc.2.1 _ _ hne' hadj hef
  have hnot : c (Sum.inl v) ∉ (G.incidenceFinset v).attach.image edgeColor := by
    intro hmem
    obtain ⟨e, _, he⟩ := Finset.mem_image.mp hmem
    exact hc.2.2 v (G.incidentEdge v e) ((mem_incidenceFinset (G := G)).1 e.2).2 he.symm
  rw [totalColorSet, Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hinj,
    Finset.card_attach, card_incidenceFinset_eq_degree]

/-- A proper total coloring of a nonempty graph needs at least `Δ(G) + 1` colors. -/
theorem succ_maxDegree_le_of_isTotalColoring [Nonempty V] {k : ℕ}
    {c : V ⊕ G.edgeSet → Fin k} (hc : G.IsTotalColoring c) :
    G.maxDegree + 1 ≤ k := by
  obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  have hcard : (G.totalColorSet c v).card = G.degree v + 1 :=
    G.card_totalColorSet_eq_degree_succ hc v
  have hle : (G.totalColorSet c v).card ≤ k := by
    simpa using Finset.card_le_univ (G.totalColorSet c v)
  omega

/-- The unique edge of `K₂`. -/
lemma completeGraph_two_edgeSet_eq (e : (completeGraph (Fin 2)).edgeSet) :
    (e : Sym2 (Fin 2)) = s(0, 1) := by
  rcases e with ⟨e, he⟩
  induction e with
  | h a b =>
    rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap

/-- The two endpoints of `K₂` are incident with the same unique edge. -/
lemma completeGraph_two_incidenceFinset (v : Fin 2) :
    (completeGraph (Fin 2)).incidenceFinset v = {s(0, 1)} := by
  ext e
  rw [mem_incidenceFinset, Finset.mem_singleton]
  constructor
  · intro ⟨he, _⟩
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

/-- The total coloring of `K₂` with vertex colors `0`, `1` and edge color `2`. -/
def completeGraphTwoTotalColoring :
    Fin 2 ⊕ (completeGraph (Fin 2)).edgeSet → Fin 3
  | Sum.inl v => if v = 0 then 0 else 1
  | Sum.inr _ => 2

/-- `completeGraphTwoTotalColoring` is a proper total coloring of `K₂`. -/
lemma isTotalColoring_completeGraphTwoTotalColoring :
    (completeGraph (Fin 2)).IsTotalColoring completeGraphTwoTotalColoring := by
  refine ⟨?_, ?_, ?_⟩
  · intro u v huv
    fin_cases u <;> fin_cases v <;>
      simp [completeGraph_eq_top, completeGraphTwoTotalColoring] at huv ⊢
  · intro e f hef _
    exact (hef (Subtype.ext ((completeGraph_two_edgeSet_eq e).trans
      (completeGraph_two_edgeSet_eq f).symm))).elim
  · intro v e _
    fin_cases v <;> simp [completeGraphTwoTotalColoring]

end SimpleGraph
