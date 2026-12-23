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
# The Wong–Zhu total weight choosability conjectures

A total weighting assigns a real number to every vertex and every edge. It is neighbour-sum
distinguishing if adjacent vertices receive different values of
$f(v) + \sum_{e \ni v} f(e)$. The graph is $(k, k')$-choosable if every assignment of $k$
allowed vertex weights and $k'$ allowed edge weights admits such a weighting.

Wong and Zhu conjectured that every graph is $(2, 2)$-choosable, and that every graph with no
isolated edge is $(1, 3)$-choosable. Both statements remain open in general. The second is the
list form of the $1$-$2$-$3$ conjecture.

MSC: 05C15.

*References:*
* T.-L. Wong and X. Zhu, *Total weight choosability of graphs*, J. Graph Theory **66** (2011),
  198–212.
* M. Karoński, T. Łuczak, and A. Thomason, *Edge weights and vertex colours*,
  J. Combin. Theory Ser. B **91** (2004), 151–157.
-/

@[expose] public section

open Finset SimpleGraph

namespace WongZhuTotalWeightChoosability

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The neighbour sum of `v`: its vertex weight plus the weights of its incident edges. -/
@[category API, AMS 5]
def neighbourSum (G : SimpleGraph V) [DecidableRel G.Adj]
    (fv : V → ℝ) (fe : Sym2 V → ℝ) (v : V) : ℝ :=
  fv v + ∑ e ∈ G.incidenceFinset v, fe e

/-- A total weighting is neighbour-sum distinguishing if adjacent vertices have different
neighbour sums. -/
@[category API, AMS 5]
def IsNeighbourSumDistinguishing (G : SimpleGraph V) [DecidableRel G.Adj]
    (fv : V → ℝ) (fe : Sym2 V → ℝ) : Prop :=
  ∀ u v, G.Adj u v → neighbourSum G fv fe u ≠ neighbourSum G fv fe v

/-- `G` is `(k, k')`-choosable if every list assignment of `k` vertex weights and `k'` edge
weights admits a neighbour-sum distinguishing total weighting from those lists. -/
@[category API, AMS 5]
def IsTotalWeightChoosable (G : SimpleGraph V) [DecidableRel G.Adj] (k k' : ℕ) : Prop :=
  ∀ (LV : V → Finset ℝ) (LE : Sym2 V → Finset ℝ),
    (∀ v, (LV v).card = k) → (∀ e ∈ G.edgeFinset, (LE e).card = k') →
      ∃ (fv : V → ℝ) (fe : Sym2 V → ℝ),
        (∀ v, fv v ∈ LV v) ∧ (∀ e ∈ G.edgeFinset, fe e ∈ LE e) ∧
          IsNeighbourSumDistinguishing G fv fe

/-- `G` has no isolated edge: no edge has both endpoints of degree `1`. -/
@[category API, AMS 5]
def NoIsolatedEdge (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∀ u v, G.Adj u v → 2 ≤ G.degree u ∨ 2 ≤ G.degree v

/--
**Wong–Zhu $(1, 3)$-choosability conjecture (2011).**

Every finite simple graph with no isolated edge is $(1, 3)$-choosable.
-/
@[category research open, AMS 5]
theorem wong_zhu_one_three_choosable :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NoIsolatedEdge G → IsTotalWeightChoosable G 1 3 := by
  sorry

/--
**Wong–Zhu $(2, 2)$-choosability conjecture (2011).**

Every finite simple graph is $(2, 2)$-choosable.
-/
@[category research open, AMS 5]
theorem wong_zhu_two_two_choosable :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsTotalWeightChoosable G 2 2 := by
  sorry

/-- Choosability is monotone in both list sizes. -/
@[category test, AMS 5]
theorem isTotalWeightChoosable_mono {G : SimpleGraph V} [DecidableRel G.Adj]
    {k k' m m' : ℕ} (hk : k ≤ m) (hk' : k' ≤ m')
    (h : IsTotalWeightChoosable G k k') :
    IsTotalWeightChoosable G m m' := by
  intro LV LE hLV hLE
  have hV : ∀ v, ∃ s ⊆ LV v, s.card = k := fun v =>
    exists_subset_card_eq (by simpa [hLV v] using hk)
  choose LV' hLV'sub hLV'card using hV
  have hE : ∀ e, ∃ s ⊆ LE e, e ∈ G.edgeFinset → s.card = k' := by
    intro e
    by_cases he : e ∈ G.edgeFinset
    · obtain ⟨s, hs, hcard⟩ := exists_subset_card_eq (s := LE e) (n := k') (by
        simpa [hLE e he] using hk')
      exact ⟨s, hs, fun _ => hcard⟩
    · exact ⟨∅, empty_subset _, fun h => (he h).elim⟩
  choose LE' hLE'sub hLE'card using hE
  obtain ⟨fv, fe, hfv, hfe, hdist⟩ := h LV' LE' hLV'card fun e he => hLE'card e he
  refine ⟨fv, fe, fun v => hLV'sub v (hfv v), fun e he => hLE'sub e (hfe e he), hdist⟩

omit [DecidableEq V] in
/-- An edgeless graph is `(1, 1)`-choosable. -/
@[category test, AMS 5]
theorem isTotalWeightChoosable_one_one_of_edgeless {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.edgeFinset = ∅) :
    IsTotalWeightChoosable G 1 1 := by
  intro LV LE hLV _
  refine ⟨fun v => (card_eq_one.mp (hLV v)).choose, fun _ => 0, ?_, ?_, ?_⟩
  · intro v
    exact (card_eq_one.mp (hLV v)).choose_spec ▸ mem_singleton_self _
  · intro e he
    simp [hG] at he
  · intro u v huv
    have : s(u, v) ∈ G.edgeFinset := by
      simp [huv]
    simp [hG] at this

/-- An edgeless graph is `(2, 2)`-choosable. -/
@[category test, AMS 5]
theorem isTotalWeightChoosable_two_two_of_edgeless {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.edgeFinset = ∅) :
    IsTotalWeightChoosable G 2 2 :=
  isTotalWeightChoosable_mono (by decide) (by decide)
    (isTotalWeightChoosable_one_one_of_edgeless hG)

/-- The two endpoints of `K₂` have the same incident edge. -/
@[category API, AMS 5]
lemma completeGraph_two_incidenceFinset (v : Fin 2) :
    (completeGraph (Fin 2)).incidenceFinset v = {s(0, 1)} := by
  ext e
  rw [mem_incidenceFinset, mem_singleton]
  constructor
  · intro ⟨he, hv⟩
    induction e with
    | h a b =>
      rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
      fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap
  · intro he
    subst he
    refine ⟨?_, ?_⟩
    · rw [mem_edgeSet, completeGraph_eq_top, top_adj]
      decide
    · fin_cases v <;> simp

/-- `K₂` is not `(1, k')`-choosable for any `k'`. -/
@[category test, AMS 5]
theorem not_isTotalWeightChoosable_one_completeGraph_two (k' : ℕ) :
    ¬ IsTotalWeightChoosable (completeGraph (Fin 2)) 1 k' := by
  intro h
  let LV : Fin 2 → Finset ℝ := fun _ => {0}
  let LE : Sym2 (Fin 2) → Finset ℝ := fun _ => (range k').image fun n : ℕ => (n : ℝ)
  have hLE : ∀ e ∈ (completeGraph (Fin 2)).edgeFinset, (LE e).card = k' := by
    intro e _
    rw [card_image_of_injective]
    · simp
    · exact Nat.cast_injective
  obtain ⟨fv, fe, hfv, _, hdist⟩ := h LV LE (fun _ => by simp [LV]) hLE
  have h0 : fv 0 = 0 := by
    simpa [LV] using hfv 0
  have h1 : fv 1 = 0 := by
    simpa [LV] using hfv 1
  have hsum : neighbourSum (completeGraph (Fin 2)) fv fe 0 =
      neighbourSum (completeGraph (Fin 2)) fv fe 1 := by
    simp [neighbourSum, completeGraph_two_incidenceFinset, h0, h1]
  exact hdist 0 1 (by simp [completeGraph_eq_top]) hsum

/-- `K₂` is `(2, 1)`-choosable. -/
@[category test, AMS 5]
theorem isTotalWeightChoosable_two_one_completeGraph_two :
    IsTotalWeightChoosable (completeGraph (Fin 2)) 2 1 := by
  intro LV LE hLV hLE
  obtain ⟨a, ha⟩ := card_pos.mp (by simp [hLV 0] : 0 < (LV 0).card)
  have hb : ∃ b ∈ LV 1, b ≠ a := by
    by_contra hnone
    push Not at hnone
    have hsub : LV 1 ⊆ {a} := fun x hx => by simp [hnone x hx]
    have hcard := card_le_card hsub
    simp [hLV 1] at hcard
  obtain ⟨b, hbmem, hbne⟩ := hb
  have hedge : s((0 : Fin 2), 1) ∈ (completeGraph (Fin 2)).edgeFinset := by
    simp [completeGraph_eq_top]
  obtain ⟨w, hw⟩ := card_eq_one.mp (hLE _ hedge)
  let fv : Fin 2 → ℝ := fun v => if v = 0 then a else b
  let fe : Sym2 (Fin 2) → ℝ := fun _ => w
  refine ⟨fv, fe, ?_, ?_, ?_⟩
  · intro v
    fin_cases v <;> simp [fv, ha, hbmem]
  · intro e he
    have : e = s(0, 1) := by
      -- The only edge of `K₂` is `s(0, 1)`.
      induction e with
      | h x y =>
        rw [mem_edgeFinset, mem_edgeSet, completeGraph_eq_top, top_adj] at he
        fin_cases x <;> fin_cases y <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap
    subst this
    simp [fe, hw]
  · intro u v huv
    fin_cases u <;> fin_cases v
    · simp [completeGraph_eq_top] at huv
    · simp [neighbourSum, completeGraph_two_incidenceFinset, fv, fe]
      exact hbne.symm
    · simp [neighbourSum, completeGraph_two_incidenceFinset, fv, fe]
      exact hbne
    · simp [completeGraph_eq_top] at huv

/-- `K₂` is `(2, 2)`-choosable. -/
@[category test, AMS 5]
theorem isTotalWeightChoosable_two_two_completeGraph_two :
    IsTotalWeightChoosable (completeGraph (Fin 2)) 2 2 :=
  isTotalWeightChoosable_mono (by decide) (by decide)
    isTotalWeightChoosable_two_one_completeGraph_two

end WongZhuTotalWeightChoosability
