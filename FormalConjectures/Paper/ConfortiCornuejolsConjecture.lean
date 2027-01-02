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
# The Conforti–Cornuéjols conjecture

A clutter is a finite family of nonempty sets in which no member contains another. It packs when
the minimum cardinality of a transversal equals the maximum number of pairwise disjoint members.
It has the packing property when every minor packs, and the max-flow min-cut property when the
weighted covering and packing numbers agree for every nonnegative integer weight.

Conforti and Cornuéjols conjectured that a clutter has the max-flow min-cut property if and only
if it has the packing property. The forward implication is elementary. The converse remains open,
including for clutters of rank at most $3$.

*References:*
* M. Conforti and G. Cornuéjols, *Clutters that pack and the max flow min cut property: a
  conjecture*, 1993.
* G. Cornuéjols, *Combinatorial Optimization: Packing and Covering*, SIAM, 2001, Conjecture 1.6.
-/

@[expose] public section

open Finset

namespace ConfortiCornuejolsConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A clutter is an antichain of nonempty finite sets. -/
@[category API, AMS 5]
def IsClutter (C : Finset (Finset V)) : Prop :=
  (∀ A ∈ C, A.Nonempty) ∧ ∀ A ∈ C, ∀ B ∈ C, A ⊆ B → A = B

/-- A transversal meets every member of the clutter. -/
@[category API, AMS 5]
def IsCover (C : Finset (Finset V)) (T : Finset V) : Prop :=
  ∀ E ∈ C, (T ∩ E).Nonempty

/-- A `w`-packing assigns a multiplicity to each member so that every vertex is used at most
`w v` times. -/
@[category API, AMS 5]
def IsPacking (C : Finset (Finset V)) (w : V → ℕ) (y : Finset V → ℕ) : Prop :=
  (∀ E, E ∉ C → y E = 0) ∧
    ∀ v, ∑ E ∈ C.filter (fun E => v ∈ E), y E ≤ w v

/-- The clutter packs when some transversal and some packing for the weight `1` have the same
size. -/
@[category API, AMS 5]
def Packs (C : Finset (Finset V)) : Prop :=
  ∃ (T : Finset V) (y : Finset V → ℕ),
    IsCover C T ∧ IsPacking C (fun _ => 1) y ∧ ∑ E ∈ C, y E = T.card

/-- The max-flow min-cut property: for every nonnegative integer weight, some transversal and
some packing have the same weight. -/
@[category API, AMS 5]
def HasMFMC (C : Finset (Finset V)) : Prop :=
  ∀ w : V → ℕ, ∃ (T : Finset V) (y : Finset V → ℕ),
    IsCover C T ∧ IsPacking C w y ∧ ∑ E ∈ C, y E = ∑ v ∈ T, w v

/-- The sets obtained by deleting `D` and contracting `K`. -/
@[category API, AMS 5]
def contractedEdges (C : Finset (Finset V)) (D K : Finset V) : Finset (Finset V) :=
  (C.filter fun E => Disjoint E D).image fun E => E \ K

/-- The minor obtained by deleting `D` and contracting `K`: the inclusion-minimal sets among
the contracted edges that avoid `D`. -/
@[category API, AMS 5]
def minor (C : Finset (Finset V)) (D K : Finset V) : Finset (Finset V) :=
  (contractedEdges C D K).filter fun A =>
    ∀ B ∈ contractedEdges C D K, B ⊆ A → A ⊆ B

/-- The packing property: every minor with no empty member packs. A minor contains the empty
set precisely when some member disjoint from the deleted set is contained in the contracted
set. -/
@[category API, AMS 5]
def HasPackingProperty (C : Finset (Finset V)) : Prop :=
  ∀ D K : Finset V, Disjoint D K → (∀ F ∈ minor C D K, F.Nonempty) → Packs (minor C D K)

/--
**The Conforti–Cornuéjols conjecture.**

A clutter has the max-flow min-cut property if and only if it has the packing property.
-/
@[category research open, AMS 5]
theorem conforti_cornuejols_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Finset (Finset V)),
      IsClutter C → (HasMFMC C ↔ HasPackingProperty C) := by
  sorry

/-- The whole ground set meets every nonempty member. -/
@[category API, AMS 5]
lemma univ_isCover {C : Finset (Finset V)} (hC : ∀ E ∈ C, E.Nonempty) :
    IsCover C univ := by
  intro E hE
  obtain ⟨v, hv⟩ := hC E hE
  exact ⟨v, mem_inter.mpr ⟨mem_univ v, hv⟩⟩

omit [Fintype V] in
/-- The zero assignment is a packing for every weight. -/
@[category API, AMS 5]
lemma zero_isPacking (C : Finset (Finset V)) (w : V → ℕ) :
    IsPacking C w (fun _ => 0) := by
  refine ⟨fun _ _ => rfl, fun v => ?_⟩
  simp

omit [Fintype V] in
/-- Weak duality: every packing weight is at most every transversal weight. -/
@[category test, AMS 5]
theorem packing_le_cover {C : Finset (Finset V)} {w : V → ℕ} {y : Finset V → ℕ}
    {T : Finset V} (hy : IsPacking C w y) (hT : IsCover C T) :
    ∑ E ∈ C, y E ≤ ∑ v ∈ T, w v := by
  have hcard : ∀ E ∈ C, 1 ≤ (T ∩ E).card := fun E hE =>
    card_pos.mpr (hT E hE)
  have hmul : ∑ E ∈ C, y E ≤ ∑ E ∈ C, (T ∩ E).card * y E := by
    refine sum_le_sum fun E hE => ?_
    simpa using Nat.mul_le_mul_right (y E) (hcard E hE)
  have hrewrite : ∀ E ∈ C, (T ∩ E).card * y E = ∑ v ∈ T ∩ E, y E := by
    intro E _
    simp [sum_const, mul_comm]
  have hfilter : ∀ E ∈ C, ∑ v ∈ T ∩ E, y E = ∑ v ∈ T, if v ∈ E then y E else 0 := by
    intro E _
    rw [← sum_filter]
    apply sum_congr
    · ext v
      simp [mem_inter]
    · intro v hv
      rfl
  have hswap :
      ∑ E ∈ C, ∑ v ∈ T, (if v ∈ E then y E else 0) =
        ∑ v ∈ T, ∑ E ∈ C, (if v ∈ E then y E else 0) :=
    sum_comm
  have hinner : ∀ v ∈ T, ∑ E ∈ C, (if v ∈ E then y E else 0) =
      ∑ E ∈ C.filter (fun E => v ∈ E), y E := by
    intro v _
    rw [sum_filter]
  calc
    ∑ E ∈ C, y E ≤ ∑ E ∈ C, (T ∩ E).card * y E := hmul
    _ = ∑ E ∈ C, ∑ v ∈ T ∩ E, y E := sum_congr rfl hrewrite
    _ = ∑ E ∈ C, ∑ v ∈ T, (if v ∈ E then y E else 0) := sum_congr rfl hfilter
    _ = ∑ v ∈ T, ∑ E ∈ C, (if v ∈ E then y E else 0) := hswap
    _ = ∑ v ∈ T, ∑ E ∈ C.filter (fun E => v ∈ E), y E := sum_congr rfl hinner
    _ ≤ ∑ v ∈ T, w v := sum_le_sum fun v _ => hy.2 v

omit [Fintype V] in
/-- The empty clutter has the max-flow min-cut property. -/
@[category test, AMS 5]
theorem empty_hasMFMC : HasMFMC (∅ : Finset (Finset V)) := by
  intro w
  refine ⟨∅, fun _ => 0, ?_, zero_isPacking _ _, ?_⟩
  · intro E hE
    simp at hE
  · simp

omit [Fintype V] in
/-- A clutter with a single nonempty member has the max-flow min-cut property. -/
@[category test, AMS 5]
theorem singleton_hasMFMC {E : Finset V} (hE : E.Nonempty) :
    HasMFMC ({E} : Finset (Finset V)) := by
  intro w
  obtain ⟨v0, hv0, hmin⟩ := E.exists_min_image w hE
  refine ⟨{v0}, fun F => if F = E then w v0 else 0, ?_, ?_, ?_⟩
  · intro F hF
    have : F = E := mem_singleton.mp hF
    subst this
    exact ⟨v0, mem_inter.mpr ⟨mem_singleton_self _, hv0⟩⟩
  · refine ⟨?_, ?_⟩
    · intro F hF
      have : F ≠ E := by
        intro h
        exact hF (h ▸ mem_singleton_self _)
      simp [this]
    · intro v
      by_cases hv : v ∈ E
      · have hfilter : ({E} : Finset (Finset V)).filter (fun F => v ∈ F) = {E} := by
          ext F
          constructor
          · intro hF
            exact (mem_filter.mp hF).1
          · intro hF
            have : F = E := mem_singleton.mp hF
            exact mem_filter.mpr ⟨hF, this ▸ hv⟩
        simp [hfilter]
        exact hmin v hv
      · have hfilter : ({E} : Finset (Finset V)).filter (fun F => v ∈ F) = ∅ := by
          ext F
          constructor
          · intro hF
            have hFE : F = E := mem_singleton.mp (mem_filter.mp hF).1
            exact (hv (hFE ▸ (mem_filter.mp hF).2)).elim
          · intro hF
            simp at hF
        simp [hfilter]
  · simp

/-- The three edges of a triangle. -/
@[category API, AMS 5]
def triangle : Finset (Finset (Fin 3)) :=
  {{0, 1}, {0, 2}, {1, 2}}

/-- The triangle clutter does not pack: every transversal has size at least `2`, while every
packing has size at most `1`. -/
@[category test, AMS 5]
theorem not_packs_triangle : ¬ Packs triangle := by
  rintro ⟨T, y, hT, hy, hsum⟩
  have hcover : 2 ≤ T.card := by
    by_contra hlt
    have hle : T.card ≤ 1 := Nat.lt_succ_iff.mp (Nat.lt_of_not_ge hlt)
    have hcases : T = ∅ ∨ ∃ v, T = {v} := by
      rcases Nat.eq_zero_or_pos T.card with h0 | hpos
      · exact Or.inl (card_eq_zero.mp h0)
      · have : T.card = 1 := le_antisymm hle hpos
        exact Or.inr (card_eq_one.mp this)
    rcases hcases with rfl | ⟨v, rfl⟩
    · have := hT {0, 1} (by simp [triangle])
      simp at this
    · fin_cases v
      · have := hT {1, 2} (by simp [triangle])
        simp at this
      · have := hT {0, 2} (by simp [triangle])
        simp at this
      · have := hT {0, 1} (by simp [triangle])
        simp at this
  have hpack : ∑ E ∈ triangle, y E ≤ 1 := by
    have h0 := hy.2 (0 : Fin 3)
    have h1 := hy.2 (1 : Fin 3)
    have h01 : triangle.filter (fun E => (0 : Fin 3) ∈ E) = {{0, 1}, {0, 2}} := by
      decide
    have h12 : triangle.filter (fun E => (1 : Fin 3) ∈ E) = {{0, 1}, {1, 2}} := by
      decide
    have hne : ({0, 1} : Finset (Fin 3)) ≠ {0, 2} := by decide
    have hne' : ({0, 1} : Finset (Fin 3)) ≠ {1, 2} := by decide
    rw [h01, sum_pair hne] at h0
    rw [h12, sum_pair hne'] at h1
    have h0' : y {0, 1} + y {0, 2} ≤ 1 := by simpa using h0
    have h1' : y {0, 1} + y {1, 2} ≤ 1 := by simpa using h1
    have h2 := hy.2 (2 : Fin 3)
    have h23 : triangle.filter (fun E => (2 : Fin 3) ∈ E) = {{0, 2}, {1, 2}} := by
      decide
    have hne2 : ({0, 2} : Finset (Fin 3)) ≠ {1, 2} := by decide
    rw [h23, sum_pair hne2] at h2
    have h2' : y {0, 2} + y {1, 2} ≤ 1 := by simpa using h2
    have htri : ∑ E ∈ triangle, y E = y {0, 1} + y {0, 2} + y {1, 2} := by
      have hins : triangle = insert {0, 1} (insert {0, 2} {{1, 2}}) := by decide
      have hnot1 : ({0, 1} : Finset (Fin 3)) ∉
          (insert {0, 2} {{1, 2}} : Finset (Finset (Fin 3))) := by decide
      have hnot2 : ({0, 2} : Finset (Fin 3)) ∉ ({{1, 2}} : Finset (Finset (Fin 3))) := by
        decide
      rw [hins, sum_insert hnot1, sum_insert hnot2, sum_singleton]
      ac_rfl
    omega
  omega


end ConfortiCornuejolsConjecture
