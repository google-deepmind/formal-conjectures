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
# Bondy's small cycle double cover conjecture

A *cycle double cover* (CDC) of a graph is a multiset of cycles such that every edge of the
graph lies in exactly two of them (counted with multiplicity). In 1990 J. A. Bondy conjectured
that every simple $2$-edge-connected graph on $n$ vertices has a *small* cycle double cover,
that is, a cycle double cover consisting of at most $n - 1$ cycles.

The bound $n - 1$ would be best possible: in a cycle double cover of the complete graph $K_n$,
the $2(n - 1)$ occurrences of edges incident with a fixed vertex must be paired into $n - 1$
occurrences of cycles through that vertex. The cycle double cover conjecture itself (every
bridgeless graph has some cycle double cover) was proved by OpenAI in 2026; the small cycle
double cover conjecture does not follow from that proof and remains open.

Known cases include planar $4$-connected graphs (Seyffarth).

*References:*
* [Bo90] Bondy, J. A. (1990). "Small cycle double covers of graphs." In *Cycles and Rays*
  (Montreal, 1987), NATO ASI Ser. C 301, Kluwer, pp. 21--40.
* [JSZ25] Jooken, J., Seamone, B. and Zamfirescu, C. T. (2025). "Counting small cycle double
  covers." [arXiv:2506.10604](https://arxiv.org/abs/2506.10604).
* [Ex26] (2026). "A proof of the cycle double cover conjecture by OpenAI: An exposition",
  Section 9.1. [arXiv:2607.16356](https://arxiv.org/abs/2607.16356).
-/

@[expose] public section

open SimpleGraph Finset

namespace SmallCycleDoubleCoverConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A multiset of cycles `C` is a **cycle double cover** of `G` if every edge of `G` lies on
exactly two of the cycles (counted with multiplicity in `C`). -/
def IsCycleDoubleCover (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (Cycle G)) : Prop :=
  ∀ e ∈ G.edgeFinset, (C.filter fun c => e ∈ c.edges).card = 2

/--
**Bondy's small cycle double cover conjecture (1990).**

Every simple $2$-edge-connected graph on $n$ vertices has a cycle double cover consisting of at
most $n - 1$ cycles.

*Reference:* [Bo90].
-/
@[category research open, AMS 5]
theorem small_cycle_double_cover_conjecture (n : ℕ) (G : SimpleGraph (Fin n))
    [DecidableRel G.Adj] (hG : G.IsEdgeConnected 2) :
    ∃ C : Multiset (Cycle G), IsCycleDoubleCover G C ∧ C.card ≤ n - 1 := by
  sorry

/-- The empty family of cycles is a cycle double cover exactly of the graphs with no edges. -/
@[category API, AMS 5]
theorem isCycleDoubleCover_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCycleDoubleCover G 0 ↔ G.edgeFinset = ∅ := by
  simp [IsCycleDoubleCover, Finset.eq_empty_iff_forall_notMem]

/-- The triangle `0 → 1 → 2 → 0` as a cycle of `K₃`. -/
@[category API, AMS 5]
private def k3Cycle : Cycle (completeGraph (Fin 3)) where
  base := 0
  walk := Walk.cons (by decide : (completeGraph (Fin 3)).Adj 0 1)
    (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 1 2)
      (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 2 0) Walk.nil))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

/-- Every edge of `K₃` lies on the triangle `k3Cycle`. -/
@[category API, AMS 5]
private theorem k3_edge_mem (e : Sym2 (Fin 3)) (he : e ∈ (completeGraph (Fin 3)).edgeSet) :
    e ∈ k3Cycle.edges := by
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | decide

/-- The complete graph $K_3$ is $2$-edge-connected. -/
@[category test, AMS 5]
theorem k3_isEdgeConnected_two : (completeGraph (Fin 3)).IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_not_isBridge]
  intro e
  induction e using Sym2.ind with
  | h u v =>
    rw [isBridge_iff]
    revert u v
    decide

/-- The triangle, taken twice, is a cycle double cover of $K_3$ with $2 = 3 - 1$ cycles,
witnessing sharpness of Bondy's bound at $n = 3$. -/
@[category test, AMS 5]
theorem small_cycle_double_cover_conjecture.variants.k3 :
    ∃ C : Multiset (Cycle (completeGraph (Fin 3))),
      IsCycleDoubleCover (completeGraph (Fin 3)) C ∧ C.card = 3 - 1 := by
  classical
  refine ⟨{k3Cycle, k3Cycle}, fun e he => ?_, by decide⟩
  have hmem : e ∈ k3Cycle.edges := k3_edge_mem e (mem_edgeFinset.mp he)
  show (Multiset.filter (fun c => e ∈ c.edges) ({k3Cycle, k3Cycle} : Multiset _)).card = 2
  have h1 := Multiset.filter_cons_of_pos (p := fun c : Cycle (completeGraph (Fin 3)) => e ∈ c.edges)
    (k3Cycle ::ₘ 0) hmem
  have h2 := Multiset.filter_cons_of_pos (p := fun c : Cycle (completeGraph (Fin 3)) => e ∈ c.edges)
    (0 : Multiset (Cycle (completeGraph (Fin 3)))) hmem
  rw [show ({k3Cycle, k3Cycle} : Multiset (Cycle (completeGraph (Fin 3)))) =
    k3Cycle ::ₘ k3Cycle ::ₘ 0 from rfl, h1, h2, Multiset.filter_zero]
  rfl

/-- The $4$-cycle `0 → 1 → 2 → 3 → 0` in `cycleGraph 4`. -/
@[category API, AMS 5]
private def c4Cycle : Cycle (cycleGraph 4) where
  base := 0
  walk := Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
    (Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
      (Walk.cons (by decide : (cycleGraph 4).Adj 2 3)
        (Walk.cons (by decide : (cycleGraph 4).Adj 3 0) Walk.nil)))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

/-- Every edge of `C₄` lies on the cycle `c4Cycle`. -/
@[category API, AMS 5]
private theorem c4_edge_mem (e : Sym2 (Fin 4)) (he : e ∈ (cycleGraph 4).edgeSet) :
    e ∈ c4Cycle.edges := by
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet] at he
    fin_cases a <;> fin_cases b <;> first | exact absurd he (by decide) | decide

/-- The $4$-cycle $C_4$ is $2$-edge-connected. -/
@[category test, AMS 5]
theorem c4_isEdgeConnected_two : (cycleGraph 4).IsEdgeConnected 2 := by
  rw [isEdgeConnected_two_iff_forall_not_isBridge]
  intro e
  induction e using Sym2.ind with
  | h u v =>
    rw [isBridge_iff]
    revert u v
    decide

/-- The $4$-cycle, taken twice, is a cycle double cover of $C_4$ with $2 ≤ 4 - 1$ cycles. -/
@[category test, AMS 5]
theorem small_cycle_double_cover_conjecture.variants.c4 :
    ∃ C : Multiset (Cycle (cycleGraph 4)),
      IsCycleDoubleCover (cycleGraph 4) C ∧ C.card ≤ 4 - 1 := by
  classical
  refine ⟨{c4Cycle, c4Cycle}, fun e he => ?_, by decide⟩
  have hmem : e ∈ c4Cycle.edges := c4_edge_mem e (mem_edgeFinset.mp he)
  show (Multiset.filter (fun c => e ∈ c.edges) ({c4Cycle, c4Cycle} : Multiset _)).card = 2
  have h1 := Multiset.filter_cons_of_pos (p := fun c : Cycle (cycleGraph 4) => e ∈ c.edges)
    (c4Cycle ::ₘ 0) hmem
  have h2 := Multiset.filter_cons_of_pos (p := fun c : Cycle (cycleGraph 4) => e ∈ c.edges)
    (0 : Multiset (Cycle (cycleGraph 4))) hmem
  rw [show ({c4Cycle, c4Cycle} : Multiset (Cycle (cycleGraph 4))) =
    c4Cycle ::ₘ c4Cycle ::ₘ 0 from rfl, h1, h2, Multiset.filter_zero]
  rfl

end SmallCycleDoubleCoverConjecture
