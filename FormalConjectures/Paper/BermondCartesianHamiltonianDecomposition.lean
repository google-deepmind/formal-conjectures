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
# Bermond's conjecture on Cartesian products

Bermond conjectured in 1978 that if two finite graphs each decompose into Hamiltonian cycles,
then their Cartesian product also decomposes into Hamiltonian cycles. The Cartesian product
$G \square H$ is Mathlib's box product: vertices are pairs, and two pairs are adjacent when
they agree in one coordinate and are adjacent in the other.

Kotzig proved the conjecture for two cycles. Aubert and Schneider proved it when the degree
ratio is at most $2$, and for two complete graphs. Stong proved many further cases. Goel
proved the conjecture whenever the larger factor decomposes into sufficiently many Hamiltonian
cycles. The remaining small-rank cases are still open.

*References:*
- [West, Hamiltonian decomposition of products](https://dwest.web.illinois.edu/openp/prodham.html)
- [Bermond, Ann. Discrete Math. 3 (1978)](https://doi.org/10.1016/S0167-5060(08)70500-5)
- [Stong, Discrete Math. 90 (1991)](https://doi.org/10.1016/0012-365X(91)90358-F)
- [MathWorld, Hamilton Decomposition](https://mathworld.wolfram.com/HamiltonDecomposition.html)
- [Goel, Bermond's conjecture holds at large rank, 2026](https://hexagonmath.org/2612.00350v2)
-/

@[expose] public section

namespace BermondCartesianHamiltonianDecomposition

open SimpleGraph

/-- A Hamiltonian decomposition of `G` is a nonempty finite family of Hamiltonian cycles whose
edges partition the edge set of `G`. The vertex set is required to be nonempty. -/
def HasHamiltonDecomposition {V : Type*} [DecidableEq V] (G : SimpleGraph V) : Prop :=
  Nonempty V ∧
    ∃ (k : ℕ) (_ : 1 ≤ k) (u : Fin k → V) (c : ∀ i, G.Walk (u i) (u i)),
      (∀ i, (c i).IsHamiltonianCycle) ∧
        (∀ i j, i ≠ j → ∀ e, e ∈ (c i).edgeSet → e ∉ (c j).edgeSet) ∧
          ∀ e ∈ G.edgeSet, ∃ i, e ∈ (c i).edgeSet

/-! ### Sanity checks -/

/-- The Cartesian product joins pairs that agree in one coordinate and are adjacent in the
other. -/
@[category API, AMS 5]
theorem boxProd_adj_iff {V W : Type*} (G : SimpleGraph V) (H : SimpleGraph W) (x y : V × W) :
    (G □ H).Adj x y ↔ G.Adj x.1 y.1 ∧ x.2 = y.2 ∨ H.Adj x.2 y.2 ∧ x.1 = y.1 :=
  Iff.rfl

/-- The Cartesian product has $|V(G)| \cdot |V(H)|$ vertices. -/
@[category API, AMS 5]
theorem card_boxProd {V W : Type*} [Fintype V] [Fintype W] :
    Fintype.card (V × W) = Fintype.card V * Fintype.card W :=
  Fintype.card_prod V W

/-- The standard cycle of `cycleGraph (n + 3)` is a Hamiltonian cycle. -/
@[category API, AMS 5]
theorem isHamiltonianCycle_cycleGraph_cycle (n : ℕ) :
    (cycleGraph.cycle n).IsHamiltonianCycle :=
  Walk.IsHamiltonianCycle.cycleGraph_cycle n

@[category API, AMS 5]
private lemma cycleGraph_edgeFinset_card (n : ℕ) :
    (cycleGraph (n + 3)).edgeFinset.card = n + 3 := by
  have hsum := (cycleGraph (n + 3)).sum_degrees_eq_twice_card_edges
  have hdeg : ∑ v : Fin (n + 3), (cycleGraph (n + 3)).degree v = (n + 3) * 2 := by
    simp [cycleGraph_degree_three_le]
  rw [hdeg] at hsum
  omega

@[category API, AMS 5]
private lemma cycleGraph_cycle_edgeSet (n : ℕ) :
    (cycleGraph.cycle n).edgeSet = (cycleGraph (n + 3)).edgeSet := by
  have htrail : (cycleGraph.cycle n).IsTrail := cycleGraph.isCycle_cycle.isTrail
  have hlen : (cycleGraph.cycle n).length = (cycleGraph (n + 3)).edgeSet.encard := by
    rw [cycleGraph.length_cycle, Set.encard_eq_coe_toFinset_card, Set.toFinset_card,
      ← edgeFinset_card, cycleGraph_edgeFinset_card]
  exact ((Walk.isEulerian_iff_isTrail_and_length_eq_encard_edgeSet).2 ⟨htrail, hlen⟩).edgeSet_eq

/-- Every cycle of length at least $3$ decomposes into one Hamiltonian cycle. -/
@[category API, AMS 5]
theorem hasHamiltonDecomposition_cycleGraph (n : ℕ) :
    HasHamiltonDecomposition (cycleGraph (n + 3)) := by
  refine ⟨⟨0⟩, 1, le_rfl, fun _ => 0, fun _ => cycleGraph.cycle n, ?_, ?_, ?_⟩
  · exact fun _ => isHamiltonianCycle_cycleGraph_cycle n
  · intro i j hij
    exact (hij (Subsingleton.elim i j)).elim
  · intro e he
    refine ⟨0, ?_⟩
    rwa [cycleGraph_cycle_edgeSet]

/-- The edgeless graph on two vertices has no Hamiltonian decomposition. -/
@[category API, AMS 5]
theorem not_hasHamiltonDecomposition_bot_fin_two :
    ¬ HasHamiltonDecomposition (⊥ : SimpleGraph (Fin 2)) := by
  rintro ⟨-, k, hk, u, c, hcyc, -, -⟩
  have hcard : 3 ≤ Nat.card (Fin 2) :=
    (Walk.isHamiltonianCycle_iff_isHamiltonian_tail_and_le_card (p := c ⟨0, hk⟩)).1
      (hcyc ⟨0, hk⟩) |>.2
  simp [Nat.card_eq_fintype_card] at hcard

/-- The Cartesian product of two $3$-cycles is $4$-regular. -/
@[category API, AMS 5]
theorem degree_boxProd_cycleGraph_three (x : Fin 3 × Fin 3) :
    ((cycleGraph 3) □ (cycleGraph 3)).degree x = 4 := by
  rw [degree_boxProd, cycleGraph_degree_three_le, cycleGraph_degree_three_le]

/--
**Bermond's conjecture (1978).**

If $G$ and $H$ are finite simple graphs on nonempty vertex sets that each decompose into a
nonempty family of Hamiltonian cycles, then the Cartesian product $G \square H$ also decomposes
into Hamiltonian cycles.
-/
@[category research open, AMS 5]
theorem bermond_cartesian_hamiltonian_decomposition
    {V W : Type*} [Fintype V] [Fintype W] [DecidableEq V] [DecidableEq W]
    (G : SimpleGraph V) (H : SimpleGraph W)
    (hG : HasHamiltonDecomposition G) (hH : HasHamiltonDecomposition H) :
    HasHamiltonDecomposition (G □ H) := by
  sorry

end BermondCartesianHamiltonianDecomposition
