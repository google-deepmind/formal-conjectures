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

end SimpleGraph
