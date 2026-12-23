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

@[expose] public section

/-!
# Isolated edges in simple graphs

This file defines the predicate `SimpleGraph.NoIsolatedEdge` asserting that a finite simple graph
has no connected component consisting of a single edge (equivalently, no edge whose two endpoints
both have degree `1`).
-/

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` has **no isolated edge**: no edge has both endpoints of degree `1` (equivalently, no
connected component is a single edge). -/
def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

end SimpleGraph
