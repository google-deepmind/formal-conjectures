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
# The orientable five-cycle double cover conjecture

*References:*
* [Ar84] D. Archdeacon, *Face colorings of embedded graphs*, J. Graph Theory **8** (1984), 387–398.
* [Ja88] F. Jaeger, *Nowhere-zero flow problems*, Selected Topics in Graph Theory **3** (1988),
  71–95.
* [Ou26] S. Oum, *A proof of the cycle double cover conjecture by OpenAI: an exposition*,
  [arXiv:2607.16356](https://arxiv.org/abs/2607.16356), Conjecture 21.
-/

@[expose] public section

open SimpleGraph Finset

namespace OrientableFiveCycleDoubleCover

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite set of ordered pairs is a directed even subgraph of $G$ if every pair is an edge of
$G$, no edge is used in both directions, and every vertex has equal in-degree and out-degree. -/
def IsDirectedEven (G : SimpleGraph V) (E : Finset (V × V)) : Prop :=
  (∀ p ∈ E, G.Adj p.1 p.2) ∧
    (∀ p ∈ E, (p.2, p.1) ∉ E) ∧
      ∀ v, (E.filter fun p => p.1 = v).card = (E.filter fun p => p.2 = v).card

/-- An orientable five-cycle double cover consists of five directed even subgraphs such that every
edge of $G$ lies in exactly two of them, and the two copies of each edge receive opposite
directions. -/
def HasOrientableFiveCycleDoubleCover (G : SimpleGraph V) : Prop :=
  ∃ C : Fin 5 → Finset (V × V),
    (∀ i, IsDirectedEven G (C i)) ∧
      ∀ u v, G.Adj u v →
        (univ.filter fun i => (u, v) ∈ C i ∨ (v, u) ∈ C i).card = 2 ∧
          ∀ i j, i ≠ j →
            ((u, v) ∈ C i ∨ (v, u) ∈ C i) →
              ((u, v) ∈ C j ∨ (v, u) ∈ C j) →
                ((u, v) ∈ C i ↔ (v, u) ∈ C j)

/--
The Archdeacon–Jaeger conjecture: every finite bridgeless graph has an orientable five-cycle
double cover.

The ordinary cycle double cover conjecture was claimed in 2026. The orientable five-cycle form
remains open, and it would imply Tutte's five-flow conjecture.
-/
@[category research open, AMS 5]
theorem orientable_five_cycle_double_cover_conjecture
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBridgeless) :
    HasOrientableFiveCycleDoubleCover G := by
  sorry

omit [Fintype V] in
/-- The empty directed edge set is a directed even subgraph of every graph. -/
@[category test, AMS 5]
theorem isDirectedEven_empty (G : SimpleGraph V) : IsDirectedEven G (∅ : Finset (V × V)) := by
  refine ⟨?_, ?_, ?_⟩
  · intro p hp
    simp at hp
  · intro p hp
    simp at hp
  · intro v
    simp

omit [Fintype V] [DecidableEq V] in
/-- An edgeless graph is bridgeless. -/
@[category test, AMS 5]
theorem isBridgeless_bot : (⊥ : SimpleGraph V).IsBridgeless := by
  intro e he
  simp at he

omit [Fintype V] in
/-- An edgeless graph has an orientable five-cycle double cover given by five empty members. -/
@[category test, AMS 5]
theorem bot_hasOrientableFiveCycleDoubleCover :
    HasOrientableFiveCycleDoubleCover (⊥ : SimpleGraph V) := by
  refine ⟨fun _ => ∅, fun _ => isDirectedEven_empty _, ?_⟩
  intro u v huv
  simp at huv

/-- The directed triangle $0 \to 1 \to 2 \to 0$. -/
def trianglePlus : Finset (Fin 3 × Fin 3) := {(0, 1), (1, 2), (2, 0)}

/-- The reverse directed triangle $0 \to 2 \to 1 \to 0$. -/
def triangleMinus : Finset (Fin 3 × Fin 3) := {(0, 2), (2, 1), (1, 0)}

/-- The directed triangle is a directed even subgraph of $K_3$. -/
@[category test, AMS 5]
theorem isDirectedEven_trianglePlus :
    IsDirectedEven (completeGraph (Fin 3)) trianglePlus := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The reverse directed triangle is a directed even subgraph of $K_3$. -/
@[category test, AMS 5]
theorem isDirectedEven_triangleMinus :
    IsDirectedEven (completeGraph (Fin 3)) triangleMinus := by
  refine ⟨?_, ?_, ?_⟩ <;> decide

/-- The triangle $0{-}1{-}2{-}0$ as a cycle of $K_3$. -/
def triangleWalk : (completeGraph (Fin 3)).Walk 0 0 :=
  Walk.cons (by decide : (completeGraph (Fin 3)).Adj 0 1)
    (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 1 2)
      (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 2 0) Walk.nil))

/-- The triangle walk is a cycle. -/
@[category test, AMS 5]
theorem triangleWalk_isCycle : triangleWalk.IsCycle := by
  rw [Walk.isCycle_def, Walk.isTrail_def]
  exact ⟨by decide, by simp [triangleWalk], by decide⟩

/-- Every edge of $K_3$ lies on the triangle, so $K_3$ is bridgeless. -/
@[category test, AMS 5]
theorem completeGraph_three_isBridgeless : (completeGraph (Fin 3)).IsBridgeless := by
  intro e he
  rw [isBridge_iff_forall_cycle_notMem he]
  intro hcycle
  have hmem : e ∈ triangleWalk.edges := by
    revert he
    induction e using Sym2.ind with
    | h u v =>
      fin_cases u <;> fin_cases v <;> decide
  exact hcycle triangleWalk triangleWalk_isCycle hmem

/-- The two opposite orientations of the triangle, padded by three empty members, form an
orientable five-cycle double cover of $K_3$. -/
@[category test, AMS 5]
theorem completeGraph_three_hasOrientableFiveCycleDoubleCover :
    HasOrientableFiveCycleDoubleCover (completeGraph (Fin 3)) := by
  let C : Fin 5 → Finset (Fin 3 × Fin 3) := fun i =>
    if i = 0 then trianglePlus else if i = 1 then triangleMinus else ∅
  refine ⟨C, ?_, ?_⟩
  · intro i
    fin_cases i
    · simpa [C] using isDirectedEven_trianglePlus
    · simpa [C] using isDirectedEven_triangleMinus
    · simpa [C] using isDirectedEven_empty (completeGraph (Fin 3))
    · simpa [C] using isDirectedEven_empty (completeGraph (Fin 3))
    · simpa [C] using isDirectedEven_empty (completeGraph (Fin 3))
  · intro u v huv
    revert u v
    decide

/-- The unique edge of $K_2$ is a bridge, so $K_2$ is not bridgeless. -/
@[category test, AMS 5]
theorem not_isBridgeless_completeGraph_two :
    ¬ (completeGraph (Fin 2)).IsBridgeless := by
  intro h
  have he : s((0 : Fin 2), 1) ∈ (completeGraph (Fin 2)).edgeSet := by decide
  refine h _ he ?_
  rw [isBridge_iff_forall_cycle_notMem he]
  intro v p hp _hmem
  have hlen : 3 ≤ p.length := hp.three_le_length
  have htail : p.support.tail.Nodup := hp.support_nodup
  have hle : p.support.tail.length ≤ 2 := by
    simpa using htail.length_le_card
  have htail_len : p.support.tail.length = p.length := by
    have := Walk.length_support p
    simp [List.length_tail, this]
  omega

end OrientableFiveCycleDoubleCover
