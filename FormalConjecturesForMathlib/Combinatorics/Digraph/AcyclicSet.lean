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

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Data.Finset.Basic

/-!
# Acyclic vertex sets and bicliques in digraphs
-/

@[expose] public section

namespace Digraph

variable {V : Type*}

/-- A set of vertices of the digraph `D` induces an acyclic subdigraph: every nonempty finite
subset contains a vertex with no out-neighbour inside that subset. -/
def IsAcyclicSet (D : Digraph V) (S : Set V) : Prop :=
  ∀ T : Finset V, ↑T ⊆ S → T.Nonempty → ∃ v ∈ T, ∀ w ∈ T, ¬ D.Adj v w

/-- A biclique: a set of vertices that are pairwise joined by arcs in both directions. -/
def IsBiclique (D : Digraph V) (B : Finset V) : Prop :=
  ∀ x ∈ B, ∀ y ∈ B, x ≠ y → D.Adj x y

end Digraph
