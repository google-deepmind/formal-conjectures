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
# Jaeger's dual-Hamiltonian conjecture

A connected graph is dual-Hamiltonian if its vertex set can be partitioned into two sets,
each inducing a tree. Jaeger conjectured in 1974 that every cyclically 4-edge-connected
cubic graph is dual-Hamiltonian. The planar case is equivalent to the Four Colour Theorem.

*References:*
* [Ja74] Jaeger, F. (1974). "On vertex-induced forests in cubic graphs."
  *Proceedings of the Fifth Southeastern Conference on Combinatorics, Graph Theory and
  Computing*, pp. 501--512.
* [JW99] Jackson, B. and Whitehead, C. A. (1999). "Some remarks on Jaeger's
  dual-hamiltonian conjecture." *Ann. Inst. Fourier* 49, pp. 921--926.
  [doi:10.5802/aif.1699](https://doi.org/10.5802/aif.1699)
* [Co19] Costalonga, J. P. (2019). "A note on construction of dual-Hamiltonian graphs."
  arXiv:1712.02377.
* West, D. B. *Open problems: graph theory and combinatorics*.
  <https://dwest.web.illinois.edu/openp/>
-/

@[expose] public section

open SimpleGraph

namespace JaegerDualHamiltonianConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A graph is **cubic** if every vertex has degree `3`. -/
def IsCubic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v, G.degree v = 3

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

/-- A connected graph is **dual-Hamiltonian** if its vertices can be partitioned into two
sets, each inducing a tree. This is a vertex partition, not an edge decomposition into two
trees. -/
def IsDualHamiltonian (G : SimpleGraph V) : Prop :=
  ∃ S : Finset V,
    (G.induce (S : Set V)).IsTree ∧
      (G.induce ((Sᶜ : Finset V) : Set V)).IsTree

/--
**Jaeger's dual-Hamiltonian conjecture (1974).**

Every connected cyclically `4`-edge-connected cubic graph is dual-Hamiltonian.

*Reference:* [Ja74]; [JW99, Conjecture 1].
-/
@[category research open, AMS 5]
theorem jaeger_dual_hamiltonian_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.Connected → IsCubic G → IsCyclicallyEdgeConnected G 4 → IsDualHamiltonian G := by
  sorry

/-- The complete graph `K_4` is cubic. -/
@[category test, AMS 5]
theorem isCubic_completeGraph_four : IsCubic (completeGraph (Fin 4)) := by
  intro v
  simp [complete_graph_degree]

/-- The Petersen graph is cubic. -/
@[category test, AMS 5]
theorem isCubic_petersenGraph : IsCubic petersenGraph :=
  petersenGraph_degree

/-- Cyclic edge-connectivity is monotone: a cyclically `k`-edge-connected graph is
cyclically `m`-edge-connected whenever `m ≤ k`. -/
@[category API, AMS 5]
theorem isCyclicallyEdgeConnected_of_le {V : Type*} {G : SimpleGraph V} {m k : ℕ}
    (hmk : m ≤ k) (hG : IsCyclicallyEdgeConnected G k) :
    IsCyclicallyEdgeConnected G m :=
  fun S hS => hmk.trans (hG S hS)

/-- A complete graph on a type with exactly two vertices is a tree. -/
@[category API, AMS 5]
lemma isTree_completeGraph_of_card_eq_two {α : Type*} [Fintype α]
    (hcard : Fintype.card α = 2) : (completeGraph α).IsTree := by
  have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
  refine ⟨?_, IsAcyclic.of_card_le_two ?_⟩
  · rw [completeGraph_eq_top]
    exact connected_top
  · simp [ENat.card_eq_coe_fintype_card, hcard]

/-- An induced subgraph of `K_n` on a `2`-element set is a tree. -/
@[category API, AMS 5]
lemma isTree_induce_completeGraph_of_card_eq_two {n : ℕ} {S : Finset (Fin n)}
    (hS : S.card = 2) :
    ((completeGraph (Fin n)).induce (S : Set (Fin n))).IsTree := by
  rw [completeGraph_eq_top, induce_top]
  refine isTree_completeGraph_of_card_eq_two ?_
  simpa using hS

/-- `K_4` is dual-Hamiltonian: each side of the partition `{{0,1},{2,3}}` induces an edge. -/
@[category test, AMS 5]
theorem isDualHamiltonian_completeGraph_four :
    IsDualHamiltonian (completeGraph (Fin 4)) := by
  refine ⟨{0, 1}, isTree_induce_completeGraph_of_card_eq_two (by decide), ?_⟩
  have hcompl : (({0, 1} : Finset (Fin 4))ᶜ) = {2, 3} := by decide
  rw [hcompl]
  exact isTree_induce_completeGraph_of_card_eq_two (by decide)

/-- A complete graph on at least three vertices is not a tree. -/
@[category API, AMS 5]
lemma not_isTree_completeGraph_of_three_le_card {α : Type*} [Fintype α]
    (hcard : 3 ≤ Fintype.card α) : ¬ (completeGraph α).IsTree := by
  intro hT
  have hgirth : (completeGraph α).girth = 3 := by
    rw [completeGraph_eq_top]
    refine girth_top ?_
    simp [ENat.card_eq_coe_fintype_card, hcard]
  have hzero : (completeGraph α).girth = 0 := girth_eq_zero.mpr hT.isAcyclic
  omega

/-- `K_5` is not dual-Hamiltonian: every partition of five vertices has a side of size at
least `3`, and that side induces a triangle. -/
@[category test, AMS 5]
theorem not_isDualHamiltonian_completeGraph_five :
    ¬ IsDualHamiltonian (completeGraph (Fin 5)) := by
  rintro ⟨S, hS, hSc⟩
  have hsum : S.card + Sᶜ.card = 5 := Finset.card_add_card_compl S
  have hside : 3 ≤ S.card ∨ 3 ≤ Sᶜ.card := by omega
  rcases hside with hS3 | hSc3
  · have hcard : 3 ≤ Fintype.card (S : Set (Fin 5)) := by
      rw [show Fintype.card (S : Set (Fin 5)) = S.card from Fintype.card_coe S]
      exact hS3
    have htree : (completeGraph (S : Set (Fin 5))).IsTree := by
      simpa [completeGraph_eq_top, induce_top] using hS
    exact not_isTree_completeGraph_of_three_le_card hcard htree
  · have hcard : 3 ≤ Fintype.card ((Sᶜ : Finset (Fin 5)) : Set (Fin 5)) := by
      rw [show Fintype.card ((Sᶜ : Finset (Fin 5)) : Set (Fin 5)) = Sᶜ.card from
        Fintype.card_coe Sᶜ]
      exact hSc3
    have htree : (completeGraph ((Sᶜ : Finset (Fin 5)) : Set (Fin 5))).IsTree := by
      simpa [completeGraph_eq_top, induce_top] using hSc
    exact not_isTree_completeGraph_of_three_le_card hcard htree

end JaegerDualHamiltonianConjecture
