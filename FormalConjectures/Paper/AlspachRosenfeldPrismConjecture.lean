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
# The Alspach–Rosenfeld prism conjecture

The prism of a graph $G$ is the Cartesian product $G \square K_2$. Alspach and Rosenfeld
conjectured that the prism of every $3$-connected cubic graph decomposes into two Hamiltonian
cycles. The conjecture is known for several families, including $3$-connected cubic bipartite
planar graphs and cubic Halin graphs. The general case remains open.

MSC: 05C45, 05C70.

*References:*
* B. Alspach and M. Rosenfeld, *On Hamilton decompositions of prisms over simple
  $3$-polytopes*, Graphs Combin. **2** (1986), 1–8.
* R. Čada, T. Kaiser, M. Rosenfeld, and Z. Ryjáček, *Hamiltonian decompositions of prisms
  over cubic graphs*, Discrete Math. **286** (2004), 45–56.
* M. Rosenfeld and Z. Xiang, *Hamiltonian decomposition of prisms over cubic graphs*,
  DMTCS **16**(2) (2014), 111–124,
  [dmtcs:2079](https://dmtcs.episciences.org/articles/2079).
-/

@[expose] public section

open SimpleGraph

namespace AlspachRosenfeldPrismConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- `G` is `3`-vertex-connected if it has at least four vertices and deleting fewer than three
vertices leaves a connected graph. -/
def IsThreeVertexConnected (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ S : Finset V, S.card < 3 → (G.induce {v | v ∉ S}).Connected

/--
**The Alspach–Rosenfeld conjecture (1986).**

The prism $G \square K_2$ of every finite $3$-vertex-connected cubic graph $G$ decomposes into
two edge-disjoint Hamiltonian cycles.
-/
@[category research open, AMS 5]
theorem alspach_rosenfeld_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → IsThreeVertexConnected G →
        ∃ (a₁ a₂ : V × Bool)
          (c₁ : (G □ completeGraph Bool).Walk a₁ a₁)
          (c₂ : (G □ completeGraph Bool).Walk a₂ a₂),
          c₁.IsHamiltonianCycle ∧ c₂.IsHamiltonianCycle ∧
            Disjoint c₁.edgeSet c₂.edgeSet ∧
            c₁.edgeSet ∪ c₂.edgeSet = (G □ completeGraph Bool).edgeSet := by
  sorry

omit [DecidableEq V] in
/-- If `G` is cubic, then its prism $G \square K_2$ is `4`-regular. -/
@[category test, AMS 5]
theorem prism_isRegularOfDegree_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) :
    (G □ completeGraph Bool).IsRegularOfDegree 4 := by
  intro x
  rw [degree_boxProd, hG.degree_eq, complete_graph_degree]
  simp

omit [Fintype V] [DecidableEq V] in
/-- If `G` is connected, then its prism $G \square K_2$ is connected. -/
@[category test, AMS 5]
theorem prism_connected {G : SimpleGraph V} (hG : G.Connected) :
    (G □ completeGraph Bool).Connected :=
  { preconnected := fun x y =>
      reachable_boxProd.2 ⟨hG.preconnected x.1 y.1, connected_top.preconnected x.2 y.2⟩
    nonempty := ⟨(Classical.choice hG.nonempty, false)⟩ }

/-- `K₄` is cubic. -/
@[category test, AMS 5]
theorem completeGraph_four_isRegularOfDegree_three :
    (completeGraph (Fin 4)).IsRegularOfDegree 3 := by
  intro v
  simp

/-- `K₄` is `3`-vertex-connected. -/
@[category test, AMS 5]
theorem completeGraph_four_isThreeVertexConnected :
    IsThreeVertexConnected (completeGraph (Fin 4)) := by
  refine ⟨by simp, ?_⟩
  intro S hS
  have hcard : Fintype.card {v : Fin 4 // v ∉ S} = 4 - S.card := by
    have hmem : Fintype.card {v : Fin 4 // v ∈ S} = S.card := by simp
    simp [hmem]
  have : Nonempty {v : Fin 4 // v ∉ S} := Fintype.card_pos_iff.mp (by omega)
  simp [induce_top]

end AlspachRosenfeldPrismConjecture
