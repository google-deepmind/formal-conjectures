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

/-! # Neighborhoods of sets and edges -/

@[expose] public section

namespace SimpleGraph

variable {V : Type*}

/-- The vertices adjacent to at least one member of `S`.
A member of `S` is included when it is adjacent to another member of `S`. -/
def openNeighborhoodOf (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | ∃ w ∈ S, G.Adj v w}

/-- The union of `S` with its open neighborhood. -/
def closedNeighborhoodOf (G : SimpleGraph V) (S : Set V) : Set V :=
  S ∪ G.openNeighborhoodOf S

/-- The maximum size of the union of the neighborhoods of the ends of an edge.
The ends themselves are counted. The value is zero if the graph has no edges. -/
def maxEdgeNeighborhoodSize [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ℕ :=
  Finset.univ.sup fun u =>
    (G.neighborFinset u).sup fun v => (G.neighborFinset u ∪ G.neighborFinset v).card

end SimpleGraph
