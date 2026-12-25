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

public import Mathlib.Combinatorics.Graph.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Degrees, cuts, and perfect matchings in finite multigraphs (`Graph V E`)

This file defines basic finite-combinatorics API for Mathlib's `Graph V E` multigraph type:
full loopless graphs (`Graph.IsFullLoopless`), vertex degrees (`Graph.degree`), cut edges
(`Graph.IsCutEdge`, `Graph.cutEdges`), and perfect matchings (`Graph.IsPerfectMatching`).
-/

namespace Graph

variable {V E : Type*}

/-- `G` is a loopless multigraph whose vertex and edge sets are the full ambient types `V` and
`E`. -/
def IsFullLoopless (G : Graph V E) : Prop :=
  V(G) = Set.univ ∧ E(G) = Set.univ ∧ ∀ e x, ¬ G.IsLoopAt e x

open scoped Classical in
/-- The degree of a vertex `v` in a finite loopless multigraph `G`: the number of edges
incident with `v`. -/
noncomputable def degree [Fintype E] (G : Graph V E) (v : V) : ℕ :=
  (Finset.univ.filter fun e => G.Inc e v).card

/-- `e` is a cut edge for `X` if it has one endpoint in `X` and another outside `X`. -/
def IsCutEdge (G : Graph V E) (X : Finset V) (e : E) : Prop :=
  (∃ u ∈ X, G.Inc e u) ∧ ∃ v ∉ X, G.Inc e v

open scoped Classical in
/-- The edges with one endpoint in `X` and another outside `X`. -/
noncomputable def cutEdges [Fintype E] (G : Graph V E) (X : Finset V) : Finset E :=
  Finset.univ.filter (G.IsCutEdge X)

open scoped Classical in
/-- `M` is a perfect matching of `G`: every vertex is incident with exactly one edge of `M`. -/
def IsPerfectMatching (G : Graph V E) (M : Finset E) : Prop :=
  ∀ v : V, (M.filter fun e => G.Inc e v).card = 1

end Graph
