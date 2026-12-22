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
# Hajós's cycle decomposition conjecture (1968)

Every simple Eulerian graph (a simple graph in which every vertex has even degree) on $n$ vertices
can be decomposed into at most $\lfloor (n - 1) / 2 \rfloor$ edge-disjoint cycles.

The conjecture was proposed by György Hajós and first appeared in print in Lovász [Lo68]. The
bound $\lfloor (n - 1) / 2 \rfloor$ is tight for all odd $n = 2k + 1$, as witnessed by the complete
graph $K_{2k+1}$, which has $k(2k + 1)$ edges and decomposes into $k$ Hamiltonian cycles (Walecki's
theorem). Known special cases include planar graphs (Seyffarth [Se92]), projective planar graphs
(Fan and Xu [FX02]), and graphs on at most $12$ vertices (Granville and Moisiadis [GM87],
Heinrich and Li [HL98]).

*References:*
* [Lo68] Lovász, L. (1968). "On covering of graphs." In *Theory of Graphs (Proc. Colloq., Tihany,
  1966)*, Academic Press, pp. 231--236.
* [GM87] Granville, A. and Moisiadis, A. (1987). "On Hajós' conjecture (a historical perspective)."
  *Utilitas Math.* 32, pp. 183--187.
* [Se92] Seyffarth, K. (1992). "Hajós' conjecture and small cycle decompositions of graphs."
  *Discrete Math.* 101, pp. 291--306.
* [HL98] Heinrich, K. and Li, P. (1998). "Small cycle decompositions of graphs."
  *J. Graph Theory* 28, pp. 193--205.
* [FX02] Fan, G. and Xu, B. (2002). "Hajós' conjecture and projective graphs."
  *Discrete Math.* 252, pp. 109--120.
-/

@[expose] public section

open SimpleGraph Finset

namespace HajosCycleDecompositionConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite simple graph is **Eulerian** (or an *even graph*) if every vertex has even degree. -/
def IsEulerian (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ v : V, Even (G.degree v)

open Classical in
/-- A multiset of cycles `C` is a **cycle decomposition** of `G` if every edge of `G` lies on
exactly one cycle in `C`. -/
def IsCycleDecomposition (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (Cycle G)) :
    Prop :=
  ∀ e ∈ G.edgeFinset, (C.filter fun c => e ∈ c.edges).card = 1

/--
**Hajós's cycle decomposition conjecture (1968).**

Every simple Eulerian graph on $n$ vertices can be decomposed into at most
$\lfloor (n - 1) / 2 \rfloor$ edge-disjoint cycles.
-/
@[category research open, AMS 5]
theorem hajos_cycle_decomposition_conjecture :
    ∀ (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj],
      IsEulerian G →
      ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ C.card ≤ (n - 1) / 2 := by
  sorry

/-- The empty multiset of cycles decomposes an edgeless graph. -/
@[category API, AMS 5]
lemma isCycleDecomposition_zero {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : G.edgeFinset = ∅) : IsCycleDecomposition G 0 :=
  fun e he => by simp [h] at he

/-- The empty graph on `Fin n` is Eulerian and admits the empty cycle decomposition. -/
@[category test, AMS 5]
theorem hajos_cycle_decomposition_conjecture.variants.empty (n : ℕ) :
    IsEulerian (⊥ : SimpleGraph (Fin n)) ∧
      ∃ C : Multiset (Cycle (⊥ : SimpleGraph (Fin n))),
        IsCycleDecomposition (⊥ : SimpleGraph (Fin n)) C ∧ C.card ≤ (n - 1) / 2 := by
  refine ⟨fun v => by simp, 0, isCycleDecomposition_zero (by simp), Nat.zero_le _⟩

/-- Every simple Eulerian graph on at most $2$ vertices is edgeless, so the conjecture holds for
all $n \le 2$. -/
@[category test, AMS 5]
theorem hajos_cycle_decomposition_conjecture.variants.le_two (n : ℕ) (hn : n ≤ 2)
    (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hG : IsEulerian G) :
    ∃ C : Multiset (Cycle G), IsCycleDecomposition G C ∧ C.card ≤ (n - 1) / 2 := by
  refine ⟨0, isCycleDecomposition_zero ?_, Nat.zero_le _⟩
  rw [Finset.eq_empty_iff_forall_notMem]
  intro e he
  rw [mem_edgeFinset] at he
  induction e using Sym2.ind with
  | h u v =>
    have huv : G.Adj u v := he
    have hdeg_pos : 0 < G.degree u := by
      rw [SimpleGraph.degree, Finset.card_pos]
      exact ⟨v, (SimpleGraph.mem_neighborFinset G u v).mpr huv⟩
    have hdeg_lt : G.degree u < n := by
      have h := G.degree_lt_card_verts u
      simpa using h
    obtain ⟨k, hk⟩ := hG u
    omega

/-- The triangle `0 → 1 → 2 → 0` as a cycle of `K₃`. -/
private def k3Cycle : Cycle (completeGraph (Fin 3)) where
  base := 0
  walk := Walk.cons (by decide : (completeGraph (Fin 3)).Adj 0 1)
    (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 1 2)
      (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 2 0) Walk.nil))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

/-- The complete graph $K_3$ is Eulerian and decomposes into $1 = \lfloor (3 - 1) / 2 \rfloor$
cycle. -/
@[category test, AMS 5]
theorem hajos_cycle_decomposition_conjecture.variants.k3 :
    IsEulerian (completeGraph (Fin 3)) ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin 3))),
        IsCycleDecomposition (completeGraph (Fin 3)) C ∧ C.card ≤ (3 - 1) / 2 := by
  refine ⟨fun v => by fin_cases v <;> decide, {k3Cycle}, fun e he => ?_, by decide⟩
  rw [Multiset.filter_singleton]
  split_ifs with h
  · rfl
  · exfalso
    apply h
    have he' : e ∈ (completeGraph (Fin 3)).edgeSet := mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he'
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl he' | decide

/-- The $4$-cycle `0 → 1 → 2 → 3 → 0` in `cycleGraph 4`. -/
private def c4Cycle : Cycle (cycleGraph 4) where
  base := 0
  walk := Walk.cons (by decide : (cycleGraph 4).Adj 0 1)
    (Walk.cons (by decide : (cycleGraph 4).Adj 1 2)
      (Walk.cons (by decide : (cycleGraph 4).Adj 2 3)
        (Walk.cons (by decide : (cycleGraph 4).Adj 3 0) Walk.nil)))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

/-- The $4$-cycle $C_4$ is Eulerian and decomposes into $1 = \lfloor (4 - 1) / 2 \rfloor$
cycle. -/
@[category test, AMS 5]
theorem hajos_cycle_decomposition_conjecture.variants.c4 :
    IsEulerian (cycleGraph 4) ∧
      ∃ C : Multiset (Cycle (cycleGraph 4)),
        IsCycleDecomposition (cycleGraph 4) C ∧ C.card ≤ (4 - 1) / 2 := by
  refine ⟨fun v => by fin_cases v <;> decide, {c4Cycle}, fun e he => ?_, by decide⟩
  rw [Multiset.filter_singleton]
  split_ifs with h
  · rfl
  · exfalso
    apply h
    have he' : e ∈ (cycleGraph 4).edgeSet := mem_edgeFinset.mp he
    induction e using Sym2.ind with
    | h a b =>
      rw [mem_edgeSet] at he'
      fin_cases a <;> fin_cases b <;> first | exact absurd he' (by decide) | decide

/-- The outer $5$-cycle `0 → 1 → 2 → 3 → 4 → 0` of `K₅`. -/
private def k5OuterCycle : Cycle (completeGraph (Fin 5)) where
  base := 0
  walk := Walk.cons (by decide : (completeGraph (Fin 5)).Adj 0 1)
    (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 1 2)
      (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 2 3)
        (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 3 4)
          (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 4 0) Walk.nil))))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

/-- The star $5$-cycle `0 → 2 → 4 → 1 → 3 → 0` of `K₅`. -/
private def k5StarCycle : Cycle (completeGraph (Fin 5)) where
  base := 0
  walk := Walk.cons (by decide : (completeGraph (Fin 5)).Adj 0 2)
    (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 2 4)
      (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 4 1)
        (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 1 3)
          (Walk.cons (by decide : (completeGraph (Fin 5)).Adj 3 0) Walk.nil))))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

/-- The complete graph $K_5$ is Eulerian and decomposes into $2 = \lfloor (5 - 1) / 2 \rfloor$
edge-disjoint Hamiltonian cycles, witnessing tightness of Hajós's bound at $n = 5$. -/
@[category test, AMS 5]
theorem hajos_cycle_decomposition_conjecture.variants.k5 :
    IsEulerian (completeGraph (Fin 5)) ∧
      ∃ C : Multiset (Cycle (completeGraph (Fin 5))),
        IsCycleDecomposition (completeGraph (Fin 5)) C ∧ C.card = (5 - 1) / 2 := by
  refine ⟨fun v => by fin_cases v <;> decide, {k5OuterCycle, k5StarCycle}, fun e he => ?_, by decide⟩
  have he' : e ∈ (completeGraph (Fin 5)).edgeSet := mem_edgeFinset.mp he
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he'
    rw [show ({k5OuterCycle, k5StarCycle} : Multiset _) = k5OuterCycle ::ₘ {k5StarCycle} from rfl,
      Multiset.filter_cons, Multiset.filter_singleton]
    fin_cases a <;> fin_cases b <;>
      first
      | exact absurd rfl he'
      | (split_ifs with h1 h2 h3
         · first | exact absurd h1 (by decide) | exact absurd h2 (by decide)
         · rfl
         · rfl
         · first | exact absurd (by decide) h1 | exact absurd (by decide) h3)

end HajosCycleDecompositionConjecture
