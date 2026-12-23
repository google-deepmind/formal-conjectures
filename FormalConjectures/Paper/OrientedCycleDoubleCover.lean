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
# The oriented cycle double cover conjecture

*References:*
* [Ja85] F. Jaeger, *A survey of the cycle double cover conjecture*, Ann. Discrete Math. **27**
  (1985), 1–12.
* [Zh12] C.-Q. Zhang, *Circuit Double Cover of Graphs*, Cambridge University Press, 2012.
* [Ou26] S. Oum, *A proof of the cycle double cover conjecture by OpenAI: An exposition*,
  [arXiv:2607.16356](https://arxiv.org/abs/2607.16356).
-/

@[expose] public section

open SimpleGraph

namespace OrientedCycleDoubleCover

variable {V : Type*}

/-- The directed steps of a cyclic list of vertices, including the step from the last vertex back
to the first. -/
def cycleArcs : List V → List (V × V)
  | [] => []
  | v :: vs => (v :: vs).zip (vs ++ [v])

/-- A directed cycle of `G` is a cyclic list of at least three distinct vertices whose consecutive
steps, including the closing step, are edges of `G`. -/
def IsDirectedCycle (G : SimpleGraph V) (c : List V) : Prop :=
  3 ≤ c.length ∧ c.Nodup ∧ ∀ p ∈ cycleArcs c, G.Adj p.1 p.2

/-- An oriented cycle double cover is a finite list of directed cycles such that every ordered
adjacent pair is a step of exactly one cycle. Equivalently, every edge is traversed once in each
direction. -/
def HasOrientedCycleDoubleCover [DecidableEq V] (G : SimpleGraph V) : Prop :=
  ∃ C : List (List V),
    (∀ c ∈ C, IsDirectedCycle G c) ∧
      ∀ u v, G.Adj u v → (C.filter fun c => decide ((u, v) ∈ cycleArcs c)).length = 1

/--
The oriented cycle double cover conjecture: every finite bridgeless simple graph has a collection
of directed cycles such that every edge is traversed once in each direction.

The unoriented cycle double cover conjecture was claimed proved in 2026. The oriented form remains
open. It implies the unoriented form by forgetting directions.
-/
@[category research open, AMS 5]
theorem oriented_cycle_double_cover_conjecture
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsBridgeless) :
    HasOrientedCycleDoubleCover G := by
  sorry

/-- The directed steps of the triangle `[0, 1, 2]`. -/
@[category test, AMS 5]
theorem cycleArcs_triangle :
    cycleArcs ([0, 1, 2] : List (Fin 3)) = [(0, 1), (1, 2), (2, 0)] := by
  decide

/-- The list `[0, 1, 2]` is a directed cycle of the triangle. -/
@[category test, AMS 5]
theorem triangle_directed_cycle :
    IsDirectedCycle (cycleGraph 3) ([0, 1, 2] : List (Fin 3)) := by
  refine ⟨by decide, by decide, ?_⟩
  intro p hp
  have : p = (0, 1) ∨ p = (1, 2) ∨ p = (2, 0) := by
    simpa [cycleArcs_triangle] using hp
  rcases this with rfl | rfl | rfl <;> decide

/-- The two directed triangles form an oriented cycle double cover of the triangle. -/
@[category test, AMS 5]
theorem triangle_oriented_cycle_double_cover :
    HasOrientedCycleDoubleCover (cycleGraph 3) := by
  refine ⟨[[0, 1, 2], [0, 2, 1]], ?_, ?_⟩
  · intro c hc
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
    rcases hc with rfl | rfl
    · exact triangle_directed_cycle
    · refine ⟨by decide, by decide, ?_⟩
      intro p hp
      have : p = (0, 2) ∨ p = (2, 1) ∨ p = (1, 0) := by
        simpa [cycleArcs] using hp
      rcases this with rfl | rfl | rfl <;> decide
  · intro u v huv
    fin_cases u <;> fin_cases v <;> simp_all [cycleGraph_adj, cycleArcs]

/-- An edgeless finite graph is bridgeless. -/
@[category test, AMS 5]
theorem bot_isBridgeless {V : Type*} [Fintype V] :
    (⊥ : SimpleGraph V).IsBridgeless := by
  intro e he
  simp [edgeSet_bot] at he

/-- An edgeless graph has an oriented cycle double cover given by the empty collection. -/
@[category test, AMS 5]
theorem bot_oriented_cycle_double_cover {V : Type*} [Fintype V] [DecidableEq V] :
    HasOrientedCycleDoubleCover (⊥ : SimpleGraph V) := by
  refine ⟨[], by simp, ?_⟩
  intro u v huv
  simp at huv

end OrientedCycleDoubleCover
