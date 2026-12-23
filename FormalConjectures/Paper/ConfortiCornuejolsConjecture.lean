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

/-- The minimum weight of a transversal. The hypothesis that every member is nonempty makes
`univ` a transversal, so the set of cover weights is nonempty. -/
@[category API, AMS 5]
noncomputable def minCoverWeight (C : Finset (Finset V)) (w : V → ℕ) : ℕ :=
  sInf {n | ∃ T : Finset V, IsCover C T ∧ ∑ v ∈ T, w v = n}

/-- The maximum total multiplicity of a `w`-packing. -/
@[category API, AMS 5]
noncomputable def maxPacking (C : Finset (Finset V)) (w : V → ℕ) : ℕ :=
  sSup {n | ∃ y : Finset V → ℕ, IsPacking C w y ∧ ∑ E ∈ C, y E = n}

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

/-- Deleting and contracting nothing leaves a clutter unchanged. -/
@[category API, AMS 5]
lemma minor_empty {C : Finset (Finset V)} (hC : IsClutter C) :
    minor C ∅ ∅ = C := by
  have hcontract : contractedEdges C ∅ ∅ = C := by
    ext A
    simp [contractedEdges]
  ext A
  simp only [minor, hcontract, mem_filter]
  constructor
  · intro h
    exact h.1
  · intro hA
    refine ⟨hA, ?_⟩
    intro B hB hBA
    have : B = A := hC.2 B hB A hA hBA
    simp [this]

/-- The weight that deletes `D` and contracts `K`: deleted vertices cost `0`, contracted
vertices cost `M`, and the remaining vertices cost `1`. -/
@[category API, AMS 5]
def minorWeight (D K : Finset V) (M : ℕ) (v : V) : ℕ :=
  if v ∈ D then 0 else if v ∈ K then M else 1

omit [Fintype V] in
@[category API, AMS 5]
lemma minorWeight_of_mem_left {D K : Finset V} {M : ℕ} {v : V} (hv : v ∈ D) :
    minorWeight D K M v = 0 := by
  simp [minorWeight, hv]

omit [Fintype V] in
@[category API, AMS 5]
lemma minorWeight_of_mem_right {D K : Finset V} {M : ℕ} {v : V}
    (hD : Disjoint D K) (hv : v ∈ K) :
    minorWeight D K M v = M := by
  have : v ∉ D := fun h => disjoint_left.mp hD h hv
  simp [minorWeight, this, hv]

omit [Fintype V] in
@[category API, AMS 5]
lemma minorWeight_of_not_mem {D K : Finset V} {M : ℕ} {v : V}
    (hD : v ∉ D) (hK : v ∉ K) :
    minorWeight D K M v = 1 := by
  simp [minorWeight, hD, hK]

/-- Every member of a minor is obtained by contracting some original member that avoids the
deleted set. -/
@[category API, AMS 5]
lemma exists_edge_of_mem_minor {C : Finset (Finset V)} {D K F : Finset V}
    (hF : F ∈ minor C D K) :
    ∃ E ∈ C, Disjoint E D ∧ E \ K = F := by
  have hmem : F ∈ contractedEdges C D K := (mem_filter.mp hF).1
  obtain ⟨E, hE, hEF⟩ := mem_image.mp hmem
  exact ⟨E, (mem_filter.mp hE).1, (mem_filter.mp hE).2, hEF⟩

/-- If a minor has no empty member, then no original member disjoint from the deleted set is
contained in the contracted set. -/
@[category API, AMS 5]
lemma not_subset_contracted_of_minor_nonempty {C : Finset (Finset V)} {D K E : Finset V}
    (hne : ∀ F ∈ minor C D K, F.Nonempty) (hE : E ∈ C) (hdisj : Disjoint E D)
    (hEK : E ⊆ K) : False := by
  have hmem : E \ K ∈ contractedEdges C D K :=
    mem_image.mpr ⟨E, mem_filter.mpr ⟨hE, hdisj⟩, rfl⟩
  have hempty : E \ K = ∅ := sdiff_eq_empty_iff_subset.mpr hEK
  have hmin : ∅ ∈ minor C D K := by
    refine mem_filter.mpr ⟨?_, ?_⟩
    · simpa [hempty] using hmem
    · intro B _ hB
      exact (subset_empty.mp hB).symm ▸ empty_subset _
  exact (hne ∅ hmin).ne_empty rfl

/-- Some minor edge is contained in the contraction of any original edge that survives deletion
and contraction. -/
@[category API, AMS 5]
lemma exists_minor_edge_subset {C : Finset (Finset V)} {D K E : Finset V}
    (hne : ∀ F ∈ minor C D K, F.Nonempty) (hE : E ∈ C) (hED : Disjoint E D) :
    ∃ F ∈ minor C D K, F ⊆ E \ K := by
  have hEK : ¬ E ⊆ K := fun h =>
    not_subset_contracted_of_minor_nonempty hne hE hED h
  have hcontract : E \ K ∈ contractedEdges C D K :=
    mem_image.mpr ⟨E, mem_filter.mpr ⟨hE, hED⟩, rfl⟩
  let candidates := (contractedEdges C D K).filter fun A => A ⊆ E \ K
  have hcand : candidates.Nonempty :=
    ⟨E \ K, mem_filter.mpr ⟨hcontract, Subset.rfl⟩⟩
  obtain ⟨F, hFc, hFmin⟩ := candidates.exists_min_image card hcand
  refine ⟨F, mem_filter.mpr ⟨(mem_filter.mp hFc).1, ?_⟩, (mem_filter.mp hFc).2⟩
  intro B hB hBF
  have hBc : B ∈ candidates :=
    mem_filter.mpr ⟨hB, hBF.trans (mem_filter.mp hFc).2⟩
  exact (eq_of_subset_of_card_le hBF (hFmin B hBc)).symm ▸ Subset.rfl

/-- A max-flow min-cut clutter has the packing property. Deleted vertices receive weight `0`
and contracted vertices receive a weight larger than the ground set. -/
@[category test, AMS 5]
theorem hasMFMC_imp_hasPackingProperty {C : Finset (Finset V)}
    (hMFMC : HasMFMC C) : HasPackingProperty C := by
  classical
  intro D K hDK hne
  let M := Fintype.card V + 1
  let w := minorWeight D K M
  obtain ⟨T, y, hT, hy, hEq⟩ := hMFMC w
  let U := (univ : Finset V) \ (D ∪ K)
  have hcover_le : ∀ S : Finset V, IsCover (minor C D K) S → S ⊆ U →
      IsCover C (S ∪ D) := by
    intro S hS hSU E hE
    by_cases hED : Disjoint E D
    · have hEK : ¬ E ⊆ K := fun h =>
        not_subset_contracted_of_minor_nonempty hne hE hED h
      have hdiff : (E \ K).Nonempty := by
        rw [sdiff_nonempty]
        exact hEK
      -- Some minimal minor edge sits inside `E \ K`.
      have hcontract : E \ K ∈ contractedEdges C D K :=
        mem_image.mpr ⟨E, mem_filter.mpr ⟨hE, hED⟩, rfl⟩
      obtain ⟨F, hFmin, hFsub⟩ :
          ∃ F ∈ minor C D K, F ⊆ E \ K := by
        let candidates := (contractedEdges C D K).filter fun A => A ⊆ E \ K
        have hcand : candidates.Nonempty :=
          ⟨E \ K, mem_filter.mpr ⟨hcontract, Subset.rfl⟩⟩
        obtain ⟨F, hFc, hFmin⟩ := candidates.exists_min_image card hcand
        refine ⟨F, mem_filter.mpr ⟨(mem_filter.mp hFc).1, ?_⟩, (mem_filter.mp hFc).2⟩
        intro B hB hBF
        have hBc : B ∈ candidates :=
          mem_filter.mpr ⟨hB, hBF.trans (mem_filter.mp hFc).2⟩
        have hcard : F.card ≤ B.card := hFmin B hBc
        exact eq_of_subset_of_card_le hBF hcard ▸ Subset.rfl
      obtain ⟨v, hv⟩ := hS F hFmin
      have hvS : v ∈ S := (mem_inter.mp hv).1
      have hvF : v ∈ F := (mem_inter.mp hv).2
      have hvE : v ∈ E := (mem_sdiff.mp (hFsub hvF)).1
      exact ⟨v, mem_inter.mpr ⟨mem_union_left _ hvS, hvE⟩⟩
    · obtain ⟨v, hvE, hvD⟩ := not_disjoint_iff.mp hED
      exact ⟨v, mem_inter.mpr ⟨mem_union_right _ hvD, hvE⟩⟩
  -- The minor has a transversal inside the remaining vertices.
  have hUcover : IsCover (minor C D K) U := by
    intro F hF
    obtain ⟨E, hE, hED, hEF⟩ := exists_edge_of_mem_minor hF
    have hFne : F.Nonempty := hne F hF
    obtain ⟨v, hv⟩ := hFne
    have hvE : v ∈ E := by
      have : v ∈ E \ K := hEF ▸ hv
      exact (mem_sdiff.mp this).1
    have hvD : v ∉ D := disjoint_left.mp hED hvE
    have hvK : v ∉ K := by
      have : v ∈ E \ K := hEF ▸ hv
      exact (mem_sdiff.mp this).2
    exact ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨mem_univ _, by simp [hvD, hvK]⟩, hv⟩⟩
  obtain ⟨S0, hS0, hS0min⟩ :=
    (U.powerset.filter fun S => IsCover (minor C D K) S).exists_min_image card
      ⟨U, mem_filter.mpr ⟨mem_powerset.mpr Subset.rfl, hUcover⟩⟩
  have hS0U : S0 ⊆ U := mem_powerset.mp (mem_filter.mp hS0).1
  have hS0cover : IsCover (minor C D K) S0 := (mem_filter.mp hS0).2
  have hbig : IsCover C (S0 ∪ D) := hcover_le S0 hS0cover hS0U
  have hweight_big : ∑ v ∈ S0 ∪ D, w v = S0.card := by
    have hdisj : Disjoint S0 D := by
      refine disjoint_left.mpr ?_
      intro v hvS hvD
      have : v ∈ U := hS0U hvS
      exact (mem_sdiff.mp this).2 (mem_union_left _ hvD)
    rw [sum_union hdisj]
    have hD0 : ∑ v ∈ D, w v = 0 :=
      sum_eq_zero fun v hv => minorWeight_of_mem_left hv
    have hS1 : ∑ v ∈ S0, w v = S0.card := by
      have : ∀ v ∈ S0, w v = 1 := by
        intro v hv
        have hvU : v ∈ U := hS0U hv
        have hvnot : v ∉ D ∪ K := (mem_sdiff.mp hvU).2
        exact minorWeight_of_not_mem (fun h => hvnot (mem_union_left _ h))
          (fun h => hvnot (mem_union_right _ h))
      simp [sum_congr rfl this]
    simp [hD0, hS1]
  have hmin_le : ∑ v ∈ T, w v ≤ S0.card := by
    have := packing_le_cover (C := C) (w := w) (y := y) (T := S0 ∪ D) hy hbig
    -- `hEq` says the packing attains the cover weight of `T`, so `T` is optimal.
    have hTle : ∑ v ∈ T, w v ≤ ∑ v ∈ S0 ∪ D, w v := by
      -- Every cover has weight at least the packing weight, and `T` attains it.
      have hopt : ∑ E ∈ C, y E ≤ ∑ v ∈ T, w v := packing_le_cover hy hT
      have : ∑ v ∈ T, w v = ∑ E ∈ C, y E := hEq.symm
      rw [this]
      exact packing_le_cover hy hbig
    simpa [hweight_big] using hTle
  -- An optimal cover avoids the contracted set.
  have hT_avoid_K : Disjoint T K := by
    by_contra hmeet
    obtain ⟨v, hvT, hvK⟩ := not_disjoint_iff.mp hmeet
    have hvD : v ∉ D := fun hvD => disjoint_left.mp hDK hvD hvK
    have hw : w v = M := minorWeight_of_mem_right hDK hvK
    have hMle : M ≤ ∑ v ∈ T, w v := by
      have : w v ≤ ∑ x ∈ T, w x := single_le_sum (fun _ _ => Nat.zero_le _) hvT
      simpa [hw] using this
    have hScard : S0.card ≤ Fintype.card V := card_le_univ _
    omega
  -- The part of the optimal cover outside `D` covers the minor.
  let T' := T \ D
  have hT'cover : IsCover (minor C D K) T' := by
    intro F hF
    obtain ⟨E, hE, hED, hEF⟩ := exists_edge_of_mem_minor hF
    obtain ⟨v, hv⟩ := hT E hE
    have hvT : v ∈ T := (mem_inter.mp hv).1
    have hvE : v ∈ E := (mem_inter.mp hv).2
    have hvD : v ∉ D := disjoint_left.mp hED hvE
    have hvK : v ∉ K := fun hvK => disjoint_left.mp hT_avoid_K hvT hvK
    have hvF : v ∈ F := by
      rw [← hEF]
      exact mem_sdiff.mpr ⟨hvE, hvK⟩
    exact ⟨v, mem_inter.mpr ⟨mem_sdiff.mpr ⟨hvT, hvD⟩, hvF⟩⟩
  have hT'U : T' ⊆ U := by
    intro v hv
    have hvT : v ∈ T := (mem_sdiff.mp hv).1
    have hvD : v ∉ D := (mem_sdiff.mp hv).2
    have hvK : v ∉ K := fun hvK => disjoint_left.mp hT_avoid_K hvT hvK
    exact mem_sdiff.mpr ⟨mem_univ _, by simp [hvD, hvK]⟩
  have hTweight : ∑ v ∈ T, w v = T'.card := by
    have hsplit : T = T' ∪ (T ∩ D) := by
      ext v
      by_cases hvD : v ∈ D <;> simp [T']
    have hdisj : Disjoint T' (T ∩ D) :=
      disjoint_left.mpr fun v hv hvD => (mem_sdiff.mp hv).2 (mem_inter.mp hvD).2
    rw [hsplit, sum_union hdisj]
    have hD0 : ∑ v ∈ T ∩ D, w v = 0 :=
      sum_eq_zero fun v hv => minorWeight_of_mem_left (mem_inter.mp hv).2
    have h1 : ∑ v ∈ T', w v = T'.card := by
      have : ∀ v ∈ T', w v = 1 := by
        intro v hv
        have hvU := hT'U hv
        have hvnot : v ∉ D ∪ K := (mem_sdiff.mp hvU).2
        exact minorWeight_of_not_mem (fun h => hvnot (mem_union_left _ h))
          (fun h => hvnot (mem_union_right _ h))
      simp [sum_congr rfl this]
    simp [hD0, h1]
  have hcard_le : S0.card ≤ T'.card :=
    hS0min T' (mem_filter.mpr ⟨mem_powerset.mpr hT'U, hT'cover⟩)
  have hcard_ge : T'.card ≤ S0.card := by
    have : ∑ v ∈ T, w v ≤ S0.card := hmin_le
    simpa [hTweight] using this
  have hcard_eq : T'.card = S0.card := le_antisymm hcard_ge hcard_le
  let rep : Finset V → Finset V := fun E =>
    if hE : E ∈ C ∧ Disjoint E D then
      Classical.choose (exists_minor_edge_subset hne hE.1 hE.2)
    else ∅
  have hrep : ∀ E ∈ C, Disjoint E D →
      rep E ∈ minor C D K ∧ rep E ⊆ E \ K := by
    intro E hE hED
    have hchoose := Classical.choose_spec (exists_minor_edge_subset hne hE hED)
    simpa [rep, hE, hED] using hchoose
  let y' : Finset V → ℕ := fun F =>
    ∑ E ∈ C.filter (fun E => Disjoint E D ∧ rep E = F), y E
  have hzero : ∀ E ∈ C, ¬ Disjoint E D → y E = 0 := by
    intro E hE hnd
    obtain ⟨v, hvE, hvD⟩ := not_disjoint_iff.mp hnd
    have hcap := hy.2 v
    have hw : w v = 0 := minorWeight_of_mem_left hvD
    have hle : y E ≤ ∑ F ∈ C.filter (fun F => v ∈ F), y F :=
      single_le_sum (fun _ _ => Nat.zero_le _) (mem_filter.mpr ⟨hE, hvE⟩)
    omega
  have hy' : IsPacking (minor C D K) (fun _ => 1) y' := by
    refine ⟨?_, ?_⟩
    · intro F hF
      apply sum_eq_zero
      intro E hE
      have hrepF : rep E = F := (mem_filter.mp hE).2.2
      have hED : Disjoint E D := (mem_filter.mp hE).2.1
      have hEC : E ∈ C := (mem_filter.mp hE).1
      exact (hF (hrepF ▸ (hrep E hEC hED).1)).elim
    · intro v
      by_cases hvU : v ∈ U
      · have hw : w v = 1 := by
          have hvnot : v ∉ D ∪ K := (mem_sdiff.mp hvU).2
          exact minorWeight_of_not_mem (fun h => hvnot (mem_union_left _ h))
            (fun h => hvnot (mem_union_right _ h))
        have hmaps :
            ((C.filter fun E => Disjoint E D ∧ v ∈ rep E) : Set (Finset V)).MapsTo
              rep ((minor C D K).filter fun F => v ∈ F) := by
          intro E hE
          have hEC : E ∈ C := (mem_filter.mp hE).1
          have hED : Disjoint E D := (mem_filter.mp hE).2.1
          have hvrep : v ∈ rep E := (mem_filter.mp hE).2.2
          exact mem_filter.mpr ⟨(hrep E hEC hED).1, hvrep⟩
        have hsum :
            ∑ F ∈ (minor C D K).filter (fun F => v ∈ F), y' F =
              ∑ E ∈ C.filter (fun E => Disjoint E D ∧ v ∈ rep E), y E := by
          simp only [y']
          rw [← sum_fiberwise_of_maps_to hmaps]
          refine sum_congr rfl ?_
          intro F hF
          have hfeq :
              (C.filter fun E => Disjoint E D ∧ v ∈ rep E).filter (fun E => rep E = F) =
                C.filter fun E => Disjoint E D ∧ rep E = F := by
            ext E
            simp [mem_filter]
            constructor
            · rintro ⟨⟨hC, hdisj, _hv⟩, hrepF⟩
              exact ⟨hC, hdisj, hrepF⟩
            · rintro ⟨hC, hdisj, hrepF⟩
              refine ⟨⟨hC, hdisj, ?_⟩, hrepF⟩
              exact hrepF ▸ (mem_filter.mp hF).2
          rw [hfeq]
        have hsub :
            ∑ E ∈ C.filter (fun E => Disjoint E D ∧ v ∈ rep E), y E ≤
              ∑ E ∈ C.filter (fun E => v ∈ E), y E := by
          apply sum_le_sum_of_subset_of_nonneg
          · intro E hE
            have hEC : E ∈ C := (mem_filter.mp hE).1
            have hED : Disjoint E D := (mem_filter.mp hE).2.1
            have hvrep : v ∈ rep E := (mem_filter.mp hE).2.2
            have hvEK : v ∈ E \ K := (hrep E hEC hED).2 hvrep
            exact mem_filter.mpr ⟨hEC, (mem_sdiff.mp hvEK).1⟩
          · intro _ _ _
            exact Nat.zero_le _
        have hcap := hy.2 v
        rw [hw] at hcap
        exact (hsum ▸ hsub).trans hcap
      · have hfilter : (minor C D K).filter (fun F => v ∈ F) = ∅ := by
          apply eq_empty_of_forall_notMem
          intro F hF
          have hFmin : F ∈ minor C D K := (mem_filter.mp hF).1
          have hvF : v ∈ F := (mem_filter.mp hF).2
          obtain ⟨E, hE, hED, hEF⟩ := exists_edge_of_mem_minor hFmin
          have hvEK : v ∈ E \ K := hEF ▸ hvF
          have hvD : v ∉ D := disjoint_left.mp hED (mem_sdiff.mp hvEK).1
          have hvK : v ∉ K := (mem_sdiff.mp hvEK).2
          exact hvU (mem_sdiff.mpr ⟨mem_univ _, by simp [hvD, hvK]⟩)
        simp [hfilter]
  have hmass : ∑ F ∈ minor C D K, y' F = ∑ E ∈ C, y E := by
    have hmaps :
        ((C.filter fun E => Disjoint E D) : Set (Finset V)).MapsTo rep (minor C D K) := by
      intro E hE
      exact (hrep E (mem_filter.mp hE).1 (mem_filter.mp hE).2).1
    calc
      ∑ F ∈ minor C D K, y' F
          = ∑ F ∈ minor C D K,
              ∑ E ∈ C.filter (fun E => Disjoint E D ∧ rep E = F), y E :=
            rfl
      _ = ∑ E ∈ C.filter (fun E => Disjoint E D), y E := by
            rw [← sum_fiberwise_of_maps_to hmaps]
            refine sum_congr rfl ?_
            intro F _
            apply sum_congr
            · ext E
              simp [and_assoc]
            · intro _ _
              rfl
      _ = ∑ E ∈ C, y E := by
            apply sum_subset (filter_subset _ _)
            intro E hE hnot
            have : ¬ Disjoint E D := fun h => hnot (mem_filter.mpr ⟨hE, h⟩)
            exact hzero E hE this
  refine ⟨T', y', hT'cover, hy', ?_⟩
  have hmassT : ∑ E ∈ C, y E = T'.card := by
    rw [hEq, hTweight]
  rw [hmass, hmassT, hcard_eq]

end ConfortiCornuejolsConjecture
