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
  DMTCS **16** (2015), 315–324.
-/

@[expose] public section

open Finset SimpleGraph

namespace AlspachRosenfeldPrismConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The prism of `G`: the Cartesian product of `G` with `K₂`. -/
@[category API, AMS 5]
def prism (G : SimpleGraph V) : SimpleGraph (V × Bool) where
  Adj x y := (x.2 = y.2 ∧ G.Adj x.1 y.1) ∨ (x.1 = y.1 ∧ x.2 ≠ y.2)
  symm.symm x y := by
    rintro (⟨h, hadj⟩ | ⟨h, hne⟩)
    · exact Or.inl ⟨h.symm, hadj.symm⟩
    · exact Or.inr ⟨h.symm, hne.symm⟩

instance (G : SimpleGraph V) [DecidableRel G.Adj] : DecidableRel (prism G).Adj :=
  fun _ _ => inferInstanceAs (Decidable (_ ∨ _))

omit [Fintype V] [DecidableEq V] in
/-- The prism is the box product of `G` with the complete graph on `Bool`. -/
@[category API, AMS 5]
lemma prism_eq_boxProd (G : SimpleGraph V) :
    prism G = G □ completeGraph Bool := by
  ext x y
  simp [prism, boxProd_adj, completeGraph_eq_top, and_comm, or_comm]

/-- `G` is `3`-vertex-connected if it has at least four vertices and deleting fewer than three
vertices leaves a connected graph. -/
@[category API, AMS 5]
def IsThreeVertexConnected (G : SimpleGraph V) : Prop :=
  4 ≤ Fintype.card V ∧
    ∀ S : Finset V, S.card < 3 → (G.induce {v | v ∉ S}).Connected

/-- A Hamiltonian cycle, given by an ordering of the vertices in which consecutive vertices,
including the last and the first, are adjacent. -/
@[category API, AMS 5]
def IsHamiltonianCycleOrder {W : Type*} (H : SimpleGraph W) {n : ℕ} [NeZero n]
    (σ : Fin n ≃ W) : Prop :=
  3 ≤ n ∧ ∀ i, H.Adj (σ i) (σ (i + 1))

/-- The edges of the cycle determined by a Hamiltonian ordering. -/
@[category API, AMS 5]
def cycleEdgeFinset {W : Type*} [Fintype W] [DecidableEq W] {n : ℕ} [NeZero n]
    (σ : Fin n ≃ W) : Finset (Sym2 W) :=
  univ.image fun i => s(σ i, σ (i + 1))

/-- A `4`-regular graph has a Hamiltonian decomposition if its edges split into two
Hamiltonian cycles. -/
@[category API, AMS 5]
def HasHamiltonianDecomposition {W : Type*} [Fintype W] [DecidableEq W]
    (H : SimpleGraph W) [DecidableRel H.Adj] : Prop :=
  ∃ (n : ℕ) (_ : NeZero n) (σ τ : Fin n ≃ W),
    IsHamiltonianCycleOrder H σ ∧ IsHamiltonianCycleOrder H τ ∧
      Disjoint (cycleEdgeFinset σ) (cycleEdgeFinset τ) ∧
        cycleEdgeFinset σ ∪ cycleEdgeFinset τ = H.edgeFinset

/--
**The Alspach–Rosenfeld conjecture (1986).**

The prism of every finite $3$-vertex-connected cubic graph decomposes into two Hamiltonian
cycles.
-/
@[category research open, AMS 5]
theorem alspach_rosenfeld_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → IsThreeVertexConnected G →
        HasHamiltonianDecomposition (prism G) := by
  sorry

/-- If `G` is cubic, then its prism is `4`-regular. -/
@[category test, AMS 5]
theorem prism_isRegularOfDegree_four {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsRegularOfDegree 3) :
    (prism G).IsRegularOfDegree 4 := by
  intro x
  have hbox : (G □ completeGraph Bool).degree x = G.degree x.1 + (completeGraph Bool).degree x.2 :=
    degree_boxProd x
  have hn : (prism G).neighborFinset x = (G □ completeGraph Bool).neighborFinset x := by
    ext y
    rw [mem_neighborFinset, mem_neighborFinset]
    simp [prism, boxProd_adj, completeGraph_eq_top]
    tauto
  rw [degree, hn, ← degree, hbox, hG.degree_eq, complete_graph_degree]
  simp

omit [Fintype V] [DecidableEq V] in
/-- If `G` is connected, then its prism is connected. -/
@[category test, AMS 5]
theorem prism_connected {G : SimpleGraph V} (hG : G.Connected) :
    (prism G).Connected := by
  have hK : (completeGraph Bool).Connected := connected_top
  have hbox : (G □ completeGraph Bool).Connected :=
    { preconnected := fun x y =>
        reachable_boxProd.2 ⟨hG.preconnected x.1 y.1, hK.preconnected x.2 y.2⟩
      nonempty := ⟨(Classical.choice hG.nonempty, false)⟩ }
  simpa [prism_eq_boxProd] using hbox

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
    have hmem : Fintype.card {v : Fin 4 // v ∈ S} = S.card := by
      simp
    simp [hmem]
  have hpos : 0 < Fintype.card {v : Fin 4 // v ∉ S} := by
    omega
  have : Nonempty {v : Fin 4 // v ∉ S} := Fintype.card_pos_iff.mp hpos
  simp [induce_top]

/-- The first Hamiltonian ordering of the prism of `K₄`. -/
@[category API, AMS 5]
def prismK4Order₁ : Fin 8 → Fin 4 × Bool :=
  ![(0, false), (1, false), (2, false), (3, false), (3, true), (1, true), (2, true), (0, true)]

/-- The second Hamiltonian ordering of the prism of `K₄`. -/
@[category API, AMS 5]
def prismK4Order₂ : Fin 8 → Fin 4 × Bool :=
  ![(0, false), (2, false), (2, true), (3, true), (0, true), (1, true), (1, false), (3, false)]

@[category API, AMS 5]
lemma prismK4Order₁_bijective : Function.Bijective prismK4Order₁ := by
  decide

@[category API, AMS 5]
lemma prismK4Order₂_bijective : Function.Bijective prismK4Order₂ := by
  decide

/-- The first ordering of the prism of `K₄` is a Hamiltonian cycle. -/
@[category API, AMS 5]
lemma prismK4Order₁_cycle :
    IsHamiltonianCycleOrder (prism (completeGraph (Fin 4)))
      (Equiv.ofBijective prismK4Order₁ prismK4Order₁_bijective) := by
  refine ⟨by decide, ?_⟩
  intro i
  fin_cases i <;> decide

/-- The second ordering of the prism of `K₄` is a Hamiltonian cycle. -/
@[category API, AMS 5]
lemma prismK4Order₂_cycle :
    IsHamiltonianCycleOrder (prism (completeGraph (Fin 4)))
      (Equiv.ofBijective prismK4Order₂ prismK4Order₂_bijective) := by
  refine ⟨by decide, ?_⟩
  intro i
  fin_cases i <;> decide

/-- The prism of `K₄` has a Hamiltonian decomposition. -/
@[category test, AMS 5]
theorem prism_completeGraph_four_hasHamiltonianDecomposition :
    HasHamiltonianDecomposition (prism (completeGraph (Fin 4))) := by
  refine ⟨8, inferInstance, Equiv.ofBijective prismK4Order₁ prismK4Order₁_bijective,
    Equiv.ofBijective prismK4Order₂ prismK4Order₂_bijective,
    prismK4Order₁_cycle, prismK4Order₂_cycle, ?_, ?_⟩
  · decide
  · decide

end AlspachRosenfeldPrismConjecture
