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
# Kelmans' problem on packing $3$-vertex paths in cubic $3$-connected graphs

Kelmans asked in 1984 whether every $3$-connected cubic graph $G$ has a collection of pairwise
vertex-disjoint paths of length $2$ (that is, copies of $P_3$) that covers all but at most two
vertices of $G$. Equivalently, the maximum number of pairwise vertex-disjoint $3$-vertex paths
in $G$ is $\lfloor n/3 \rfloor$, where $n$ is the number of vertices. The $3$-connectivity
hypothesis is needed: there are infinitely many $2$-connected cubic graphs for which the claim
fails.

*References:*
* [Open Problem Garden] *Partition of a cubic 3-connected graph into paths of length 2*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/partition_of_a_cubic_3_connected_graphs_into_paths_of_length_2)
* [K11] Kelmans, A. K. (2011). "Packing $3$-vertex paths in cubic $3$-connected graphs."
  [arXiv:0910.2766](https://arxiv.org/abs/0910.2766)
-/

@[expose] public section

open SimpleGraph

namespace KelmansPathPackingConjecture

/--
Three vertices `u`, `v`, `w` form a **$3$-vertex path** of `G` if they are distinct and one of
them is adjacent to both of the others.
-/
def IsThreeVertexPath {V : Type*} (G : SimpleGraph V) (u v w : V) : Prop :=
  u ≠ v ∧ u ≠ w ∧ v ≠ w ∧
    ((G.Adj u v ∧ G.Adj u w) ∨ (G.Adj v u ∧ G.Adj v w) ∨ (G.Adj w u ∧ G.Adj w v))

instance {V : Type*} (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V] (u v w : V) :
    Decidable (IsThreeVertexPath G u v w) := by
  unfold IsThreeVertexPath; infer_instance

/--
**Kelmans' problem (1984).**

Every $3$-connected cubic graph has pairwise vertex-disjoint paths of length $2$ covering all
but at most two of its vertices.
-/
@[category research open, question, AMS 5]
theorem kelmans_path_packing_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsRegularOfDegree 3 → IsKConnected G 3 →
      ∃ (S : Finset V) (P : Finset (Finset V)), S.card ≤ 2 ∧
        (∀ A ∈ P, ∃ u v w, A = {u, v, w} ∧ IsThreeVertexPath G u v w) ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
        (∀ x, x ∉ S ↔ ∃ A ∈ P, x ∈ A) := by
  sorry

/-- The vertices $0, 1, 2$ of the complete graph $K_4$ form a $3$-vertex path. -/
@[category test, AMS 5]
theorem isThreeVertexPath_completeGraph_four :
    IsThreeVertexPath (⊤ : SimpleGraph (Fin 4)) 0 1 2 := by
  decide

/-- The complete graph $K_4$ is $3$-connected and cubic, and its four vertices can be covered
by a single $3$-vertex path together with one leftover vertex. -/
@[category test, AMS 5]
theorem completeGraph_four_path_packing :
    (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 ∧ IsKConnected (⊤ : SimpleGraph (Fin 4)) 3 ∧
      ∃ (S : Finset (Fin 4)) (P : Finset (Finset (Fin 4))), S.card ≤ 2 ∧
        (∀ A ∈ P, ∃ u v w, A = {u, v, w} ∧ IsThreeVertexPath (⊤ : SimpleGraph (Fin 4)) u v w) ∧
        (∀ A ∈ P, ∀ B ∈ P, A ≠ B → Disjoint A B) ∧
        (∀ x, x ∉ S ↔ ∃ A ∈ P, x ∈ A) := by
  refine ⟨fun v => ?_, ⟨by decide, fun S hS => ?_⟩, {3}, {{0, 1, 2}}, by decide, ?_, ?_, ?_⟩
  · revert v; decide
  · have hcompl : 2 ≤ Fintype.card {x : Fin 4 // x ∈ (S : Set (Fin 4))ᶜ} := by
      have e : Fintype.card {x : Fin 4 // x ∈ (S : Set (Fin 4))ᶜ} =
          Fintype.card {x : Fin 4 // ¬ x ∈ S} :=
        Fintype.card_congr (Equiv.subtypeEquivRight fun x => Iff.rfl)
      rw [e, Fintype.card_subtype_compl (fun x => x ∈ S)]
      simp only [Fintype.card_fin, Fintype.card_coe]
      omega
    have : Nontrivial {x : Fin 4 // x ∈ (S : Set (Fin 4))ᶜ} :=
      Fintype.one_lt_card_iff_nontrivial.mp hcompl
    refine ⟨fun a b => ?_⟩
    by_cases hab : a = b
    · subst hab; exact Reachable.refl _
    · exact Adj.reachable (fun h => hab (Subtype.ext h))
  · decide
  · decide
  · decide

end KelmansPathPackingConjecture
