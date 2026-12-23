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

public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.ChromaticIndex
public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.FinCases

/-!
# Rainbow spanning trees and decompositions

Shared predicates for rainbow subgraphs, rainbow spanning trees, and rainbow spanning tree
partitions under `SimpleGraph.EdgeLabeling` and `SimpleGraph.IsProperEdgeColoring`, together with
the standard matching-coloured `K₄` obstruction.
-/

@[expose] public section

namespace SimpleGraph

variable {V α : Type*}

/-- A subgraph `H` is **rainbow** under an edge colouring `c : G.EdgeLabeling α` if distinct edges
of `G` lying in `H` receive distinct colours. -/
def IsRainbowSubgraph {G : SimpleGraph V} (c : G.EdgeLabeling α) (H : SimpleGraph V) : Prop :=
  ∀ ⦃e f : G.edgeSet⦄, e.1 ∈ H.edgeSet → f.1 ∈ H.edgeSet → c e = c f → e = f

/-- A spanning tree `T` of `G` is a **rainbow spanning tree** under `c : G.EdgeLabeling α` if
`T ≤ G`, `T.IsTree`, and `T` is rainbow under `c`. -/
def IsRainbowSpanningTree {G : SimpleGraph V} (c : G.EdgeLabeling α) (T : SimpleGraph V) : Prop :=
  T ≤ G ∧ T.IsTree ∧ IsRainbowSubgraph c T

/-- A family `T : Fin k → SimpleGraph V` is a **rainbow spanning tree partition** of `G` under
`c : G.EdgeLabeling α` if each `T i` is a rainbow spanning tree of `G` and every edge of `G`
belongs to a unique `T i`. -/
def IsRainbowSpanningTreePartition {G : SimpleGraph V} {k : ℕ}
    (c : G.EdgeLabeling α) (T : Fin k → SimpleGraph V) : Prop :=
  (∀ i, IsRainbowSpanningTree c (T i)) ∧
  (∀ e ∈ G.edgeSet, ∃! i, e ∈ (T i).edgeSet)

/-- The edgeless graph is trivially rainbow under any edge colouring. -/
lemma isRainbowSubgraph_bot {G : SimpleGraph V} (c : G.EdgeLabeling α) :
    IsRainbowSubgraph c ⊥ := by
  intro e _ he
  simp at he

/-- Under a proper edge colouring of the complete graph, every star is a rainbow spanning tree. -/
lemma starGraph_isRainbowSpanningTree_top {c : (⊤ : SimpleGraph V).EdgeLabeling α}
    (hc : (⊤ : SimpleGraph V).IsProperEdgeColoring c) (r : V) :
    IsRainbowSpanningTree c (starGraph r) := by
  refine ⟨le_top, isTree_starGraph r, ?_⟩
  intro e f he hf hcol
  by_contra hne
  have hr_e : r ∈ e.1 := by
    rcases e with ⟨e, _⟩
    induction e using Sym2.ind with
    | h a b =>
      rcases (starGraph_adj.mp he).2 with rfl | rfl <;> simp
  have hr_f : r ∈ f.1 := by
    rcases f with ⟨f, _⟩
    induction f using Sym2.ind with
    | h a b =>
      rcases (starGraph_adj.mp hf).2 with rfl | rfl <;> simp
  exact hc e f hne ⟨r, hr_e, hr_f⟩ hcol

/-- The proper `3`-edge-colouring of `K₄` whose colour classes are the three perfect matchings. -/
def k4MatchingColoring : (⊤ : SimpleGraph (Fin 4)).EdgeLabeling (Fin 3) := fun e =>
  if e.1 = s(0, 1) ∨ e.1 = s(2, 3) then 0
  else if e.1 = s(0, 2) ∨ e.1 = s(1, 3) then 1
  else 2

/-- `k4MatchingColoring` is a proper `3`-edge-colouring of `K₄`. -/
lemma k4MatchingColoring_proper :
    (⊤ : SimpleGraph (Fin 4)).IsProperEdgeColoring k4MatchingColoring := by
  have hmem : ∀ e : (⊤ : SimpleGraph (Fin 4)).edgeSet,
      e.1 = s(0, 1) ∨ e.1 = s(2, 3) ∨ e.1 = s(0, 2) ∨ e.1 = s(1, 3) ∨
      e.1 = s(0, 3) ∨ e.1 = s(1, 2) := by
    rintro ⟨e, he⟩
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, top_adj] at he
      fin_cases a <;> fin_cases b <;> dsimp only <;> first | exact absurd rfl he | decide
  intro e f hne ⟨v, hve, hvf⟩
  rcases hmem e with he | he | he | he | he | he <;>
    rcases hmem f with hf | hf | hf | hf | hf | hf
  all_goals
    first
    | exact (hne (Subtype.ext (he.trans hf.symm))).elim
    | (simp [k4MatchingColoring, he, hf]; done)
    | (rw [he] at hve; rw [hf] at hvf; fin_cases v <;> simp at hve hvf)

end SimpleGraph
