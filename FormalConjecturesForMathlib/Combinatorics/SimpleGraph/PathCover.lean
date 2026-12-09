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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Real.Basic
public import Mathlib.Order.Lattice.Nat

@[expose] public section

namespace SimpleGraph

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A family of paths covering all vertices without overlaps. -/
def IsPathCover (G : SimpleGraph α) (P : Finset (Finset α)) : Prop :=
  (∀ s1 ∈ P, ∀ s2 ∈ P, s1 ≠ s2 → Disjoint s1 s2) ∧
  (Finset.univ ⊆ P.biUnion id) ∧
  (∀ s ∈ P, ∃ (u v : α) (p : G.Walk u v), p.IsPath ∧ s = p.support.toFinset)

/-- Minimum size of a path cover of `G`. -/
noncomputable def pathCoverNumber (G : SimpleGraph α) : ℕ :=
  sInf { k | ∃ P : Finset (Finset α), P.card = k ∧ IsPathCover G P }

namespace Walk

variable {V : Type*} {G : SimpleGraph V}

/-- A vertex of a path has at most two neighbours along the path. -/
theorem IsPath.ncard_neighborSet_toSubgraph_le_two {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) (x : V) : (p.toSubgraph.neighborSet x).ncard ≤ 2 := by
  by_cases hn : p.Nil
  · have : p.toSubgraph.neighborSet x = ∅ := by
      ext y
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun h => not_nil_of_adj_toSubgraph h hn
    simp [this]
  by_cases hx : x ∈ p.support
  · obtain ⟨i, rfl, hi⟩ := mem_support_iff_exists_getVert.1 hx
    rcases Nat.eq_zero_or_pos i with h0 | hpos
    · subst h0
      simp [getVert_zero, hp.neighborSet_toSubgraph_startpoint hn]
    · rcases hi.lt_or_eq with hlt | heq
      · rw [hp.ncard_neighborSet_toSubgraph_internal_eq_two hpos.ne' hlt]
      · subst heq
        simp [getVert_length, hp.neighborSet_toSubgraph_endpoint hn]
  · have : p.toSubgraph.neighborSet x = ∅ := by
      ext y
      simp only [Subgraph.mem_neighborSet, Set.mem_empty_iff_false, iff_false]
      exact fun h => hx (mem_support_of_adj_toSubgraph h)
    simp [this]

/-- A vertex of a walk that visits at least two vertices has a neighbour along the walk. -/
theorem exists_adj_toSubgraph_of_mem_support {u v x y : V} {p : G.Walk u v}
    (hx : x ∈ p.support) (hy : y ∈ p.support) (hxy : x ≠ y) : ∃ z, p.toSubgraph.Adj x z := by
  have hx' : x ∈ p.toSubgraph.verts := by simpa using hx
  have hy' : y ∈ p.toSubgraph.verts := by simpa using hy
  have : Nontrivial p.toSubgraph.verts :=
    ⟨⟨⟨x, hx'⟩, ⟨y, hy'⟩, fun h => hxy (congrArg Subtype.val h)⟩⟩
  exact p.toSubgraph_connected.preconnected.exists_adj_of_nontrivial ⟨x, hx'⟩

end Walk

end SimpleGraph
