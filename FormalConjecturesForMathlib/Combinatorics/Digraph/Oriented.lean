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
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Card

@[expose] public section

/-!
# Oriented graphs and neighbourhoods in Mathlib `Digraph`

This file defines oriented graphs (`Digraph.IsOriented`), out- and in-neighbourhoods
(`Digraph.outNeighbors`, `Digraph.inNeighbors`), and out- and in-degrees
(`Digraph.outDegree`, `Digraph.inDegree`) for Mathlib's `Digraph`.
-/

namespace Digraph

variable {V : Type*}

/-- A digraph is an **oriented graph** if it has no loops and no pair of opposite arcs. -/
def IsOriented (D : Digraph V) : Prop :=
  (∀ v, ¬ D.Adj v v) ∧ ∀ u v, D.Adj u v → ¬ D.Adj v u

/-- The out-neighbourhood `N⁺(v)` of `v`: the vertices `w` with an arc `v → w`. -/
def outNeighbors [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun w => D.Adj v w

/-- The in-neighbourhood `N⁻(v)` of `v`: the vertices `u` with an arc `u → v`. -/
def inNeighbors [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : Finset V :=
  Finset.univ.filter fun u => D.Adj u v

/-- The out-degree of a vertex `v` in a finite digraph. -/
def outDegree [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (D.outNeighbors v).card

/-- The in-degree of a vertex `v` in a finite digraph. -/
def inDegree [Fintype V] (D : Digraph V) [DecidableRel D.Adj] (v : V) : ℕ :=
  (D.inNeighbors v).card

end Digraph
