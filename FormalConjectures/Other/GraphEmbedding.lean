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
# Linear-size sphere triangulations containing a graph

This file formalizes a question about embedding every finite graph into a triangulation of a
fixed manifold, with the number of faces bounded linearly by the size of the graph. We use the
6-sphere suggested in the source.

*Reference:* [GitHub issue #5019](https://github.com/google-deepmind/formal-conjectures/issues/5019)
-/

@[expose] public section

open Geometry

namespace SimpleGraph

/-- A graph embeds as a subcomplex of a geometric simplicial complex if its vertices inject into
the vertices of the complex and every graph edge maps to a one-dimensional face. -/
def EmbedsAsSubcomplex {V 𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜] [AddCommGroup E]
    [Module 𝕜 E] [DecidableEq E] (G : SimpleGraph V)
    (K : SimplicialComplex 𝕜 E) : Prop :=
  ∃ f : V ↪ E, (∀ v, f v ∈ K.vertices) ∧
    ∀ ⦃v w⦄, G.Adj v w → {f v, f w} ∈ K.faces

/-- The vertex map witnessing a graph embedding takes every graph vertex to a complex vertex. -/
@[category API, AMS 5 57]
theorem EmbedsAsSubcomplex.vertex_mem {V 𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E] {G : SimpleGraph V}
    {K : SimplicialComplex 𝕜 E} (h : G.EmbedsAsSubcomplex K) (v : V) :
    h.choose v ∈ K.vertices :=
  h.choose_spec.left v

/-- The vertex map witnessing a graph embedding takes every graph edge to a face. -/
@[category API, AMS 5 57]
theorem EmbedsAsSubcomplex.edge_mem {V 𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E] {G : SimpleGraph V}
    {K : SimplicialComplex 𝕜 E} (h : G.EmbedsAsSubcomplex K) {v w : V} (hvw : G.Adj v w) :
    {h.choose v, h.choose w} ∈ K.faces :=
  h.choose_spec.right hvw

/-- The graph with no vertices embeds into every geometric simplicial complex. -/
@[category test, AMS 5 57]
theorem empty_embedsAsSubcomplex {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]
    (K : SimplicialComplex 𝕜 E) :
    (⊥ : SimpleGraph Empty).EmbedsAsSubcomplex K := by
  let f : Empty ↪ E := ⟨Empty.elim, fun v ↦ v.elim⟩
  exact ⟨f, fun v ↦ v.elim, fun {v} ↦ v.elim⟩

/-- The one-vertex edgeless graph embeds precisely when the complex has a vertex. -/
@[category test, AMS 5 57]
theorem bot_unit_embedsAsSubcomplex_iff {𝕜 E : Type*} [Ring 𝕜] [PartialOrder 𝕜]
    [AddCommGroup E] [Module 𝕜 E] [DecidableEq E]
    (K : SimplicialComplex 𝕜 E) :
    (⊥ : SimpleGraph Unit).EmbedsAsSubcomplex K ↔ K.vertices.Nonempty := by
  constructor
  · rintro ⟨f, hf, -⟩
    exact ⟨f (), hf ()⟩
  · rintro ⟨x, hx⟩
    refine ⟨⟨fun _ ↦ x, fun _ _ _ ↦ Subsingleton.elim _ _⟩, fun _ ↦ hx, ?_⟩
    simp

end SimpleGraph

namespace GraphEmbedding

/-- The unit 6-sphere. -/
noncomputable abbrev SphereSix := Metric.sphere (0 : EuclideanSpace ℝ (Fin 7)) 1

/-- A geometric simplicial complex triangulates the 6-sphere if its underlying polyhedron is
homeomorphic to the unit 6-sphere. -/
def TriangulatesSphereSix {d : ℕ}
    (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))) : Prop :=
  Nonempty (K.space ≃ₜ SphereSix)

/-- Is there a constant $C$ such that every nonempty finite graph with $n$ vertices and $m$ edges
embeds as a subcomplex of a triangulation of $S^6$ having at most $C(n+m)$ nonempty faces? -/
@[category research open, question, AMS 5 57]
theorem graph_embedding_conjecture :
    ∃ C : ℕ, ∀ (V : Type) [Fintype V] [Nonempty V] [DecidableEq V] (G : SimpleGraph V)
      [DecidableRel G.Adj], ∃ (d : ℕ) (K : SimplicialComplex ℝ (EuclideanSpace ℝ (Fin d))),
        TriangulatesSphereSix K ∧ G.EmbedsAsSubcomplex K ∧ K.faces.Finite ∧
          K.faces.ncard ≤ C * (Fintype.card V + G.edgeFinset.card) := by
  sorry

end GraphEmbedding
