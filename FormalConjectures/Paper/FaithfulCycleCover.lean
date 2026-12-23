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
# Seymour's faithful cycle cover conjecture

*References:*
* [Se79] P. D. Seymour, *Sums of circuits*, in Graph Theory and Related Topics
  (J. A. Bondy and U. S. R. Murty, eds.), Academic Press, 1979, 341–355.
* [OpG] Open Problem Garden, *Faithful cycle covers*,
  https://www.openproblemgarden.org/op/faithful_cycle_covers
* [Die05] R. Diestel, *The cycle space of an infinite graph*,
  Combin. Probab. Comput. **14** (2005), 59–79.
-/

@[expose] public section

open SimpleGraph

namespace FaithfulCycleCover

variable {V : Type*}

/-- An edge crosses the cut determined by `S` when exactly one of its ends lies in `S`. -/
def Crosses (S : Finset V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun u v => u ∈ S ∧ v ∉ S ∨ v ∈ S ∧ u ∉ S, by
    intro u v
    apply propext
    constructor <;> intro h <;> tauto⟩ e

/-- Boolean test for whether an edge crosses the cut determined by `S`. -/
def crossesB [DecidableEq V] (S : Finset V) : Sym2 V → Bool :=
  Sym2.lift ⟨fun u v => decide (u ∈ S ∧ v ∉ S ∨ v ∈ S ∧ u ∉ S), by
    intro u v
    simp [or_comm, and_comm]⟩

instance [DecidableEq V] (S : Finset V) (e : Sym2 V) : Decidable (Crosses S e) :=
  decidable_of_iff (crossesB S e = true) <| by
    refine Sym2.inductionOn e ?_
    intro u v
    simp [Crosses, crossesB, Sym2.lift_mk]

/-- Crossing a cut depends only on which ends lie in the cut. -/
@[category API, AMS 5]
lemma crosses_mk (S : Finset V) (u v : V) :
    Crosses S s(u, v) ↔ u ∈ S ∧ v ∉ S ∨ v ∈ S ∧ u ∉ S :=
  Iff.rfl

/-- The weight that equals `n` on every edge of `G` and `0` off the edge set. -/
def edgeWeight (G : SimpleGraph V) [DecidableRel G.Adj] (n : ℕ) (e : Sym2 V) : ℕ :=
  if e ∈ G.edgeSet then n else 0

/-- The total weight of the edges of `G` that cross the cut determined by `S`. -/
def cutWeight [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Sym2 V → ℕ) (S : Finset V) : ℕ :=
  ∑ e ∈ G.edgeFinset.filter (Crosses S), p e

/-- A weight is admissible when it vanishes off the edge set, every cut has even total weight,
and no edge of a cut carries more than half of that cut's weight. -/
def IsAdmissible [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (p : Sym2 V → ℕ) : Prop :=
  (∀ e, e ∉ G.edgeSet → p e = 0) ∧
    ∀ S : Finset V,
      Even (cutWeight G p S) ∧
        ∀ e ∈ G.edgeFinset, Crosses S e → 2 * p e ≤ cutWeight G p S

/-- A list of cycles is a faithful cover of `p` when every edge of `G` lies in exactly `p e`
of the cycles. -/
def HasFaithfulCover [DecidableEq V] (G : SimpleGraph V) (p : Sym2 V → ℕ) : Prop :=
  ∃ L : List (Cycle G),
    ∀ e ∈ G.edgeSet, (L.filter fun c => decide (e ∈ c.edges)).length = p e

/--
**Seymour's faithful cycle cover conjecture.**

If `p` is an admissible weight on the edges of a finite graph and `p e` is even for every edge
`e`, then the graph has a list of cycles in which every edge `e` occurs exactly `p e` times.

The constant weight `2` is admissible on every bridgeless graph, so the conjecture contains the
cycle double cover conjecture. The cycle double cover conjecture was claimed proved in 2026.
The faithful form, which prescribes the multiplicity of each edge, remains open.
-/
@[category research open, AMS 5]
theorem faithful_cycle_cover_conjecture {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (p : Sym2 V → ℕ)
    (hadm : IsAdmissible G p) (heven : ∀ e ∈ G.edgeSet, Even (p e)) :
    HasFaithfulCover G p := by
  sorry

/-- The zero weight is admissible on every finite graph. -/
@[category test, AMS 5]
theorem zero_weight_admissible {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsAdmissible G (edgeWeight G 0) := by
  refine ⟨fun e he => by simp [edgeWeight, he], fun S => ⟨⟨0, by simp [cutWeight, edgeWeight]⟩, ?_⟩⟩
  intro e he _
  have : e ∈ G.edgeSet := mem_edgeFinset.mp he
  simp [cutWeight, edgeWeight, this]

/-- The empty list is a faithful cover of the zero weight. -/
@[category test, AMS 5]
theorem zero_weight_faithful {V : Type} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    HasFaithfulCover G (edgeWeight G 0) := by
  refine ⟨[], ?_⟩
  intro e he
  simp [edgeWeight, he]

/-- The edges of the single-edge graph. -/
@[category API, AMS 5]
lemma cycleGraph_two_edgeFinset :
    (cycleGraph 2).edgeFinset = {s(0, 1)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    fin_cases u <;> fin_cases v <;>
      simp [mem_edgeFinset, cycleGraph_adj', Sym2.eq_swap]

/-- The weight `2` on a single edge is not admissible: the cut at one endpoint has weight `2`,
and the edge itself already carries that whole weight. -/
@[category test, AMS 5]
theorem single_edge_weight_two_not_admissible :
    ¬ IsAdmissible (cycleGraph 2) (edgeWeight (cycleGraph 2) 2) := by
  intro h
  have hedge : s((0 : Fin 2), 1) ∈ (cycleGraph 2).edgeFinset := by
    simp [cycleGraph_two_edgeFinset]
  have hcross : Crosses ({0} : Finset (Fin 2)) s(0, 1) := by
    simp [crosses_mk]
  have hle := (h.2 ({0} : Finset (Fin 2))).2 _ hedge hcross
  have hmem : s((0 : Fin 2), 1) ∈ (cycleGraph 2).edgeSet := mem_edgeFinset.mp hedge
  have hfilter :
      (cycleGraph 2).edgeFinset.filter (Crosses ({0} : Finset (Fin 2))) = {s(0, 1)} := by
    ext e
    simp only [Finset.mem_filter, cycleGraph_two_edgeFinset, Finset.mem_singleton]
    constructor
    · exact And.left
    · intro he
      subst he
      exact ⟨rfl, hcross⟩
  have hweight : cutWeight (cycleGraph 2) (edgeWeight (cycleGraph 2) 2) {0} = 2 := by
    simp [cutWeight, hfilter, edgeWeight, hmem]
  have hp : edgeWeight (cycleGraph 2) 2 s(0, 1) = 2 := by
    simp [edgeWeight, hmem]
  omega

/-- The closed walk `0 → 1 → 2 → 0` on the triangle. -/
def triangleWalk : (cycleGraph 3).Walk (0 : Fin 3) 0 :=
  Walk.cons (show (cycleGraph 3).Adj 0 1 by decide)
    (Walk.cons (show (cycleGraph 3).Adj 1 2 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 2 0 by decide) Walk.nil))

/-- The walk `0 → 1 → 2 → 0` is a cycle. -/
@[category API, AMS 5]
lemma triangleWalk_isCycle : triangleWalk.IsCycle := by
  rw [Walk.isCycle_def]
  refine ⟨?_, ?_, ?_⟩
  · simp [triangleWalk, Walk.isTrail_def]
  · simp [triangleWalk]
  · simp [triangleWalk]

/-- The triangle cycle based at `0`. -/
def triangleCycle : Cycle (cycleGraph 3) where
  base := 0
  walk := triangleWalk
  isCycle := triangleWalk_isCycle

/-- The edges of the triangle cycle. -/
@[category API, AMS 5]
lemma triangleCycle_edges :
    triangleCycle.edges = [s(0, 1), s(1, 2), s(2, 0)] := by
  simp [triangleCycle, Cycle.edges, triangleWalk]

/-- The edges of the triangle. -/
@[category API, AMS 5]
lemma cycleGraph_three_edgeFinset :
    (cycleGraph 3).edgeFinset = {s(0, 1), s(1, 2), s(2, 0)} := by
  ext e
  induction e using Sym2.inductionOn with
  | _ u v =>
    fin_cases u <;> fin_cases v <;> decide

/-- Every edge of the triangle lies on the triangle cycle. -/
@[category test, AMS 5]
theorem triangle_edge_mem_cycle (e : Sym2 (Fin 3)) (he : e ∈ (cycleGraph 3).edgeSet) :
    e ∈ triangleCycle.edges := by
  have : e ∈ (cycleGraph 3).edgeFinset := mem_edgeFinset.mpr he
  simp only [cycleGraph_three_edgeFinset, Finset.mem_insert, Finset.mem_singleton] at this
  simp [triangleCycle_edges, this]

/-- A nonempty proper cut of the triangle is crossed by exactly two edges. -/
@[category API, AMS 5]
lemma triangle_cutWeight (S : Finset (Fin 3)) :
    cutWeight (cycleGraph 3) (edgeWeight (cycleGraph 3) 2) S =
      if S = ∅ ∨ S = Finset.univ then 0 else 4 := by
  have hmem : ∀ e ∈ (cycleGraph 3).edgeFinset, edgeWeight (cycleGraph 3) 2 e = 2 := by
    intro e he
    simp [edgeWeight, mem_edgeFinset.mp he]
  simp only [cutWeight]
  rw [Finset.sum_congr rfl (fun e he => hmem e (Finset.mem_filter.mp he).1)]
  simp only [Finset.sum_const, smul_eq_mul]
  have hcard :
      ((cycleGraph 3).edgeFinset.filter (Crosses S)).card =
        if S = ∅ ∨ S = Finset.univ then 0 else 2 := by
    rw [cycleGraph_three_edgeFinset]
    revert S
    decide
  rw [hcard]
  split_ifs <;> simp

/-- The weight `2` is admissible on the triangle. -/
@[category test, AMS 5]
theorem triangle_weight_two_admissible :
    IsAdmissible (cycleGraph 3) (edgeWeight (cycleGraph 3) 2) := by
  refine ⟨fun e he => by simp [edgeWeight, he], fun S => ⟨?_, ?_⟩⟩
  · rw [triangle_cutWeight]
    split_ifs <;> decide
  · intro e he hcross
    have hp : edgeWeight (cycleGraph 3) 2 e = 2 := by
      simp [edgeWeight, mem_edgeFinset.mp he]
    rw [hp, triangle_cutWeight]
    have hS : ¬ (S = ∅ ∨ S = Finset.univ) := by
      rintro (rfl | rfl)
      · revert hcross
        refine Sym2.inductionOn e ?_
        intro u v
        simp [crosses_mk]
      · revert hcross
        refine Sym2.inductionOn e ?_
        intro u v
        simp [crosses_mk]
    simp [hS]

/-- The triangle, taken twice, is a faithful cover of the weight `2`. -/
@[category test, AMS 5]
theorem triangle_weight_two_faithful :
    HasFaithfulCover (cycleGraph 3) (edgeWeight (cycleGraph 3) 2) := by
  refine ⟨[triangleCycle, triangleCycle], ?_⟩
  intro e he
  have hmem : e ∈ triangleCycle.edges := triangle_edge_mem_cycle e he
  simp [edgeWeight, he, hmem]

end FaithfulCycleCover
