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
# The adjacent vertex distinguishing total coloring conjecture

A proper total coloring colors vertices and edges so that adjacent vertices, incident edges,
and each edge with its endpoints receive different colors. The color set of a vertex is its
own color together with the colors of its incident edges. The coloring is adjacent vertex
distinguishing if adjacent vertices have different color sets.

Zhang, Chen, Li, Yao, Lu, and Wang conjectured that every finite simple graph has such a
coloring with at most $\Delta + 3$ colors. The sum-distinguishing conjecture of Pilśniak and
Woźniak would imply this statement, but the set-distinguishing bound remains open.

MSC: 05C15.

*References:*
* [ZCL+05] Z. Zhang, X. Chen, J. Li, B. Yao, X. Lu, and J. Wang,
  *On adjacent-vertex-distinguishing total coloring of graphs*,
  Sci. China Ser. A **48** (2005), 289–299.
  [doi:10.1360/03ys0207](https://doi.org/10.1360/03ys0207)
* [PW15] M. Pilśniak and M. Woźniak, *On the total-neighbour-distinguishing index by sums*,
  Graphs Combin. **31** (2015), 771–782.
  [doi:10.1007/s00373-013-1399-4](https://doi.org/10.1007/s00373-013-1399-4)
-/

@[expose] public section

open Finset SimpleGraph

namespace AvdTotalColoringConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A proper total `k`-coloring whose color sets distinguish adjacent vertices. -/
@[category API, AMS 5]
def IsAVDTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (c : V ⊕ G.edgeSet → Fin k) : Prop :=
  G.IsTotalColoring c ∧ ∀ u v, G.Adj u v → G.totalColorSet c u ≠ G.totalColorSet c v

/-- `G` has an adjacent-vertex-distinguishing proper total coloring with `k` colors. -/
@[category API, AMS 5]
def HasAVDTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ) : Prop :=
  ∃ c : V ⊕ G.edgeSet → Fin k, IsAVDTotalColoring G k c

/--
**The adjacent vertex distinguishing total coloring conjecture
(Zhang–Chen–Li–Yao–Lu–Wang, 2005).**

Every finite simple graph has an adjacent-vertex-distinguishing proper total coloring with at
most $\Delta + 3$ colors.
-/
@[category research open, AMS 5]
theorem avd_total_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      HasAVDTotalColoring G (G.maxDegree + 3) := by
  sorry

omit [DecidableEq V] in
/-- AVD total colorability is monotone in the number of colors. -/
@[category test, AMS 5]
theorem hasAVDTotalColoring_mono {G : SimpleGraph V} [DecidableRel G.Adj] {k m : ℕ}
    (hkm : k ≤ m) (h : HasAVDTotalColoring G k) :
    HasAVDTotalColoring G m := by
  obtain ⟨c, hc⟩ := h
  let c' : V ⊕ G.edgeSet → Fin m := fun x => Fin.castLE hkm (c x)
  refine ⟨c', ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      exact (Fin.castLE_injective hkm).ne (hc.1.1 u v huv)
    · intro e f hef hadj
      exact (Fin.castLE_injective hkm).ne (hc.1.2.1 e f hef hadj)
    · intro v e hv
      exact (Fin.castLE_injective hkm).ne (hc.1.2.2 v e hv)
  · intro u v huv hsame
    apply hc.2 u v huv
    have himage : ∀ w,
        G.totalColorSet c' w = (G.totalColorSet c w).image (Fin.castLE hkm) := by
      intro w
      ext a
      simp [SimpleGraph.totalColorSet, c']
    exact image_injective (Fin.castLE_injective hkm) (by simpa [himage] using hsame)

omit [DecidableEq V] in
/-- An edgeless graph on a nonempty vertex set has an AVD total coloring with one color. -/
@[category test, AMS 5]
theorem hasAVDTotalColoring_one_of_edgeless [Nonempty V] :
    HasAVDTotalColoring (⊥ : SimpleGraph V) 1 := by
  have hempty : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e => by
    have : (e : Sym2 V) ∈ (∅ : Set (Sym2 V)) := by
      simpa using e.2
    exact this.elim⟩
  refine ⟨fun _ => 0, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro u v huv
      simp at huv
    · intro e
      exact (hempty.false e).elim
    · intro v e
      exact (hempty.false e).elim
  · intro u v huv
    simp at huv

/-- `K₂` has an AVD total coloring with three colors. -/
@[category test, AMS 5]
theorem hasAVDTotalColoring_completeGraph_two :
    HasAVDTotalColoring (completeGraph (Fin 2)) 3 := by
  refine ⟨completeGraphTwoTotalColoring, isTotalColoring_completeGraphTwoTotalColoring, ?_⟩
  intro u v huv
  have hset : ∀ w : Fin 2,
      (completeGraph (Fin 2)).totalColorSet completeGraphTwoTotalColoring w =
        {completeGraphTwoTotalColoring (Sum.inl w), 2} := by
    intro w
    have hcard : ((completeGraph (Fin 2)).incidenceFinset w).attach.card = 1 := by
      simp [completeGraph_two_incidenceFinset]
    obtain ⟨e0, he0⟩ := card_eq_one.mp hcard
    rw [SimpleGraph.totalColorSet, he0]
    simp [completeGraphTwoTotalColoring]
  fin_cases u <;> fin_cases v
  · simp [completeGraph_eq_top] at huv
  · simp [hset, completeGraphTwoTotalColoring]
    decide
  · simp [hset, completeGraphTwoTotalColoring]
    decide
  · simp [completeGraph_eq_top] at huv

/-- `K₃` has no AVD total coloring with three colors. -/
@[category test, AMS 5]
theorem not_hasAVDTotalColoring_completeGraph_three_three :
    ¬ HasAVDTotalColoring (completeGraph (Fin 3)) 3 := by
  rintro ⟨c, hc⟩
  have hdeg : ∀ v : Fin 3, (completeGraph (Fin 3)).degree v = 2 := by
    intro v
    simp
  have hset : ∀ v : Fin 3, (completeGraph (Fin 3)).totalColorSet c v = univ := by
    intro v
    apply (card_eq_iff_eq_univ (s := (completeGraph (Fin 3)).totalColorSet c v)).1
    rw [(completeGraph (Fin 3)).card_totalColorSet_eq_degree_succ hc.1 v, hdeg v]
    simp
  exact hc.2 0 1 (by simp [completeGraph_eq_top]) (by simp [hset])

end AvdTotalColoringConjecture
