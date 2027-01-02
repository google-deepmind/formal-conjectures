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

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected

/-!
# Cyclic edge-connectivity

Cycle-separating edge cuts and the cyclic edge-connectivity of a finite graph.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A connected component of `G` **contains a cycle** if the subgraph induced by that
component is not acyclic. -/
def ComponentHasCycle (G : SimpleGraph V) (c : G.ConnectedComponent) : Prop :=
  ¬ (G.induce c.supp).IsAcyclic

/-- A finite set of edges is a **cycle-separating cut** if every member is an edge of `G`
and deleting those edges leaves at least two connected components that contain cycles. -/
def IsCycleSeparatingEdgeCut (G : SimpleGraph V) (S : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ S, e ∈ G.edgeSet) ∧
    ∃ c₁ c₂ : (G.deleteEdges (S : Set (Sym2 V))).ConnectedComponent,
      c₁ ≠ c₂ ∧
        ComponentHasCycle (G.deleteEdges (S : Set (Sym2 V))) c₁ ∧
        ComponentHasCycle (G.deleteEdges (S : Set (Sym2 V))) c₂

/-- `G` is **cyclically `k`-edge-connected** if every cycle-separating edge cut has size at
least `k`. -/
def IsCyclicallyEdgeConnected (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∀ S : Finset (Sym2 V), IsCycleSeparatingEdgeCut G S → k ≤ S.card

/-- The **cyclic edge-connectivity** of `G` is the least size of a cycle-separating edge cut,
or `⊤` if `G` has no cycle-separating edge cut. -/
noncomputable def cyclicEdgeConnectivity (G : SimpleGraph V) : ℕ∞ :=
  sInf {n : ℕ∞ | ∃ S : Finset (Sym2 V),
    IsCycleSeparatingEdgeCut G S ∧ (S.card : ℕ∞) = n}

/-- Cyclic edge-connectivity is monotone: a cyclically `k`-edge-connected graph is
cyclically `m`-edge-connected whenever `m ≤ k`. -/
theorem isCyclicallyEdgeConnected_of_le {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    (hmk : m ≤ k) (hG : IsCyclicallyEdgeConnected G k) :
    IsCyclicallyEdgeConnected G m :=
  fun S hS => hmk.trans (hG S hS)

omit [Fintype V] [DecidableEq V] in
/-- The empty graph has no cycle-separating edge cut, so its cyclic edge-connectivity is
infinite. -/
theorem cyclicEdgeConnectivity_bot :
    cyclicEdgeConnectivity (⊥ : SimpleGraph V) = ⊤ := by
  have hcut : ∀ S : Finset (Sym2 V),
      ¬ IsCycleSeparatingEdgeCut (⊥ : SimpleGraph V) S := by
    intro S hS
    obtain ⟨c, -, -, hc, -⟩ := hS.2
    refine hc ?_
    have hbot :
        (((⊥ : SimpleGraph V).deleteEdges (S : Set (Sym2 V))).induce c.supp) = ⊥ := by
      ext x y
      simp [deleteEdges]
      rfl
    rw [hbot]
    exact isAcyclic_bot

  have hempty :
      {n : ℕ∞ | ∃ S : Finset (Sym2 V),
        SimpleGraph.IsCycleSeparatingEdgeCut (⊥ : SimpleGraph V) S ∧ (S.card : ℕ∞) = n} = ∅ := by
    ext n
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨S, hS, -⟩
    exact hcut S hS
  simp [SimpleGraph.cyclicEdgeConnectivity, hempty]

end SimpleGraph
