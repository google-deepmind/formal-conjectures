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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Weighted degrees and neighbour-sum-distinguishing weightings

Shared definitions for edge-weightings and total weightings of finite simple graphs, including
`SimpleGraph.weightedDegree`, `SimpleGraph.IsVertexColouringWeighting`,
`SimpleGraph.totalWeightSum`, `SimpleGraph.IsNeighbourSumDistinguishing`, and
`SimpleGraph.NoIsolatedEdge`.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The **weighted degree** of `v` under an edge weighting `w : Sym2 V → W`: the sum of the
weights of the edges incident to `v`. -/
def weightedDegree {W : Type*} [AddCommMonoid W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → W) (v : V) : W :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- An edge weighting `w` of `G` is **vertex-colouring** (neighbour-sum distinguishing) if adjacent
vertices receive different weighted degrees. -/
def IsVertexColouringWeighting {W : Type*} [AddCommMonoid W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (w : Sym2 V → W) : Prop :=
  ∀ u v, G.Adj u v → G.weightedDegree w u ≠ G.weightedDegree w v

/-- The **total weight sum** (neighbour sum) of `v` under vertex weights `fv` and edge weights
`fe`: its vertex weight plus the sum of the weights of its incident edges. -/
def totalWeightSum {W : Type*} [AddCommMonoid W] (G : SimpleGraph V) [DecidableRel G.Adj]
    (fv : V → W) (fe : Sym2 V → W) (v : V) : W :=
  fv v + G.weightedDegree fe v

/-- A total weighting `(fv, fe)` is **neighbour-sum distinguishing** if adjacent vertices receive
different total weight sums. -/
def IsNeighbourSumDistinguishing {W : Type*} [AddCommMonoid W] (G : SimpleGraph V)
    [DecidableRel G.Adj] (fv : V → W) (fe : Sym2 V → W) : Prop :=
  ∀ u v, G.Adj u v → G.totalWeightSum fv fe u ≠ G.totalWeightSum fv fe v

/-- `G` has **no isolated edge**: no edge has both endpoints of degree `1` (equivalently, no
connected component is a single edge). -/
def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

/-- The two endpoints of `K₂` are incident with the same unique edge `s(0, 1)`. -/
lemma completeGraph_two_incidenceFinset_eq (v : Fin 2) :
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

/-- `K₂` admits no vertex-colouring edge weighting: both endpoints share the unique edge. -/
theorem not_isVertexColouringWeighting_completeGraph_two {W : Type*} [AddCommMonoid W]
    (w : Sym2 (Fin 2) → W) :
    ¬ (completeGraph (Fin 2)).IsVertexColouringWeighting w := by
  intro hw
  refine hw 0 1 (by decide) ?_
  simp only [weightedDegree, completeGraph_two_incidenceFinset_eq, Finset.sum_singleton]

end SimpleGraph
