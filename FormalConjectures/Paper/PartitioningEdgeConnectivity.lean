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
# Partitioning edge-connectivity

*References:*
* [Open Problem Garden, Partitioning edge-connectivity]
  (http://www.openproblemgarden.org/op/partitioning_edge_connectivity)
* Nash-Williams, C. St. J. A. (1961). "Edge-disjoint spanning trees of finite graphs."
  *J. London Math. Soc.* 36, pp. 445--450.
* Tutte, W. T. (1961). "On the problem of decomposing a graph into $n$ connected factors."
  *J. London Math. Soc.* 36, pp. 221--230.
-/

@[expose] public section

open SimpleGraph

namespace PartitioningEdgeConnectivity

variable {V : Type*}

/-- The spanning subgraph of $G$ whose edges are the edges of $G$ that lie in $A$. -/
def spanningEdges (G : SimpleGraph V) (A : Set (Sym2 V)) : SimpleGraph V :=
  G ⊓ fromEdgeSet A

/--
**Partitioning edge-connectivity** (DeVos).

Let $a$ and $b$ be natural numbers and let $G$ be an $(a + b + 2)$-edge-connected graph. Does
there exist a partition of $E(G)$ into sets $A$ and $B$ such that the spanning subgraph with
edge set $A$ is $a$-edge-connected and the spanning subgraph with edge set $B$ is
$b$-edge-connected?

By the Nash-Williams--Tutte theorem, the conclusion holds whenever $G$ is
$2(a + b)$-edge-connected.
-/
@[category research open, question, AMS 5]
theorem partitioning_edge_connectivity :
    ∀ a b : ℕ, ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      G.IsEdgeConnected (a + b + 2) →
      ∃ A B : Set (Sym2 V), Disjoint A B ∧ A ∪ B = G.edgeSet ∧
        (spanningEdges G A).IsEdgeConnected a ∧ (spanningEdges G B).IsEdgeConnected b := by
  sorry

/-- The spanning subgraph of $K_3$ consisting of all of its edges is $K_3$ itself. -/
@[category test, AMS 5]
theorem spanningEdges_edgeSet_completeGraph_three :
    spanningEdges (completeGraph (Fin 3)) (completeGraph (Fin 3)).edgeSet =
      completeGraph (Fin 3) := by
  ext u v
  simp [spanningEdges, fromEdgeSet]

/-- A graph with no edges on three vertices is not preconnected. -/
@[category test, AMS 5]
theorem not_preconnected_bot_fin_three : ¬ (⊥ : SimpleGraph (Fin 3)).Preconnected := by
  intro h
  have h01 : (⊥ : SimpleGraph (Fin 3)).Reachable 0 1 := h 0 1
  rw [reachable_bot] at h01
  exact absurd h01 (by decide)

/-- The spanning subgraph of $K_3$ with no edges is not $1$-edge-connected. -/
@[category test, AMS 5]
theorem not_isEdgeConnected_spanningEdges_empty :
    ¬ (spanningEdges (completeGraph (Fin 3)) ∅).IsEdgeConnected 1 := by
  intro h
  have hbot : spanningEdges (completeGraph (Fin 3)) ∅ = ⊥ := by
    ext u v
    simp [spanningEdges, fromEdgeSet]
  rw [hbot, isEdgeConnected_iff] at h
  have := h (s := ∅) (by simp)
  rw [deleteEdges_empty] at this
  exact not_preconnected_bot_fin_three this

end PartitioningEdgeConnectivity
