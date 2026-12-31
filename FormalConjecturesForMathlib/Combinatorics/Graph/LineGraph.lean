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

public import Mathlib.Combinatorics.Graph.Simple
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

@[expose] public section

/-!
# Line graphs of multigraphs

This file defines the line graph `Graph.lineGraph` of a multigraph `G : Graph α β` as a
`SimpleGraph E(G)`, where two distinct edges are adjacent if and only if they share a vertex.
For a simple graph `S : SimpleGraph α`, `(Graph.ofSimpleGraph S).lineGraph` is canonically
isomorphic to Mathlib's `S.lineGraph`.
-/

namespace Graph

variable {α β : Type*}

/-- The **line graph** of a multigraph `G : Graph α β` is the simple graph on the edge set `E(G)`
in which two distinct edges are adjacent if and only if they are incident to a common vertex.

Proper edge-colourings (respectively, proper list edge-colourings) of a loopless multigraph `G`
correspond bijectively to proper vertex colourings (respectively, proper list vertex colourings)
of `G.lineGraph`. -/
def lineGraph (G : Graph α β) : SimpleGraph E(G) where
  Adj e f := e ≠ f ∧ ∃ v, G.Inc e.1 v ∧ G.Inc f.1 v
  symm.symm _ _ := fun ⟨hne, v, he, hf⟩ => ⟨hne.symm, v, hf, he⟩

@[simp]
lemma lineGraph_adj (G : Graph α β) (e f : E(G)) :
    G.lineGraph.Adj e f ↔ e ≠ f ∧ ∃ v, G.Inc e.1 v ∧ G.Inc f.1 v :=
  Iff.rfl

/-- Converting a `SimpleGraph` into a `Graph` produces a loopless multigraph. -/
instance ofSimpleGraph_loopless (S : SimpleGraph α) : (Graph.ofSimpleGraph S).Loopless := by
  rw [Graph.loopless_iff_forall_ne_of_adj]
  intro u v huv
  exact S.ne_of_adj ((Graph.ofSimpleGraph_adj_iff u v).mp huv)

/-- For a simple graph `S`, the multigraph line graph of `Graph.ofSimpleGraph S` is canonically
isomorphic to `S.lineGraph`. -/
def lineGraphOfSimpleGraphIso (S : SimpleGraph α) :
    (Graph.ofSimpleGraph S).lineGraph ≃g S.lineGraph where
  toEquiv := Equiv.refl S.edgeSet
  map_rel_iff' {e f} := by
    rw [SimpleGraph.lineGraph_adj_iff_exists, lineGraph_adj]
    refine and_congr_right fun _ => exists_congr fun v => ?_
    have hmem : ∀ (x : S.edgeSet), (Graph.ofSimpleGraph S).Inc x.1 v ↔ v ∈ (x : Sym2 α) := by
      intro x
      constructor
      · rintro ⟨y, hxy, _⟩
        rw [hxy]
        exact Sym2.mem_mk_left v y
      · intro hv
        obtain ⟨y, hy⟩ := Sym2.mem_iff_exists.mp hv
        exact ⟨y, hy, x.2⟩
    exact and_congr (hmem e).symm (hmem f).symm

/-- A banana (bond) multigraph between two distinct vertices is loopless. -/
lemma banana_loopless {u v : α} (huv : u ≠ v) (E : Set β) :
    (Graph.banana u v E).Loopless where
  not_isLoopAt e x := by
    rw [Graph.banana_isLoopAt]
    rintro ⟨_, _, rfl⟩
    exact huv rfl

/-- The line graph of a banana (bond) multigraph is a complete graph, since every pair of distinct
parallel edges shares both endpoints. -/
lemma lineGraph_banana_eq_top (u v : α) (E : Set β) :
    (Graph.banana u v E).lineGraph = ⊤ := by
  ext e f
  simp only [lineGraph_adj, SimpleGraph.top_adj, and_iff_left_iff_imp]
  intro _
  exact ⟨u, (Graph.banana_inc).mpr ⟨e.2, Or.inl rfl⟩, (Graph.banana_inc).mpr ⟨f.2, Or.inl rfl⟩⟩

end Graph
