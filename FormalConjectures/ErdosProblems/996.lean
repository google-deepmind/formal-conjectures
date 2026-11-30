/-
Copyright 2025 The Formal Conjectures Authors.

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
# Erdős Problem 996

*Reference:*
 - [erdosproblems.com/996](https://www.erdosproblems.com/996)
 - [Er49d] Erdös, P. "On the strong law of large numbers." Transactions of the American Mathematical
    Society 67.1 (1949): 51-56.
 - [Ma66] Matsuyama, Noboru. "On the strong law of large numbers." Tohoku Mathematical Journal,
    Second Series 18.3 (1966): 259-269.
-/

@[expose] public section

namespace Erdos996

section
open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real

noncomputable def fourierPartial {T : ℝ} [hT : Fact (0 < T)] (f : Lp ℂ 2 (@haarAddCircle T hT))
    (k : ℕ) : AddCircle T → ℂ :=
  fun x => ∑ i ∈ Icc (-k : ℤ) k, fourierCoeff f i • fourier i x

end

section -- DyadicIndep.lean

open MeasureTheory Set Finset
open scoped ENNReal

/-- Canonical coordinate in `[0, 1)` of `x : AddCircle (1 : ℝ)`. -/
noncomputable def circleCoord' (x : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)

/-- Event that the `d`-bit spike at dyadic shift `v` fires: `2^v • x ∈ [0, 2^{-d})`. -/
def spikeHit (v d : ℕ) : Set (AddCircle (1 : ℝ)) :=
  {x | ((AddCircle.equivIco (1 : ℝ) 0 ((2 ^ v : ℕ) • x) : ℝ)) < (2 : ℝ)⁻¹ ^ d}

@[category API, AMS 42]
lemma measurableSet_spikeHit (v d : ℕ) : MeasurableSet (spikeHit v d) := by
  have h1 : Measurable (fun x : AddCircle (1 : ℝ) => (2 ^ v : ℕ) • x) := by
    have heq : (fun x : AddCircle (1 : ℝ) => (2 ^ v : ℕ) • x) =
        (fun x : AddCircle (1 : ℝ) => ((2 ^ v : ℕ) : ℤ) • x) := by
      ext x
      exact (natCast_zsmul x (2 ^ v)).symm
    rw [heq]
    exact (continuous_zsmul ((2 ^ v : ℕ) : ℤ)).measurable
  have h2 : Measurable (fun x : AddCircle (1 : ℝ) =>
      (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)) :=
    measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable
  exact measurableSet_Iio.preimage (h2.comp h1)

/- ### Internal Helpers for Dyadic Interval Decomposition -/

@[category API, AMS 42]
private lemma haarAddCircle_eq_volume_Ico {S : Set (AddCircle (1 : ℝ))} (hS : MeasurableSet S) :
    AddCircle.haarAddCircle (T := 1) S =
      volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S ∩ Set.Ico (0 : ℝ) 1) := by
  have hvol : (volume : Measure (AddCircle (1 : ℝ))) = AddCircle.haarAddCircle (T := 1) := by
    rw [AddCircle.volume_eq_smul_haarAddCircle (T := 1)]
    simp
  rw [← hvol, AddCircle.add_projection_respects_measure (1 : ℝ) 0 hS]
  have h01 : (0 : ℝ) + 1 = 1 := zero_add 1
  rw [h01]
  have hrestrict : volume.restrict (Set.Ioc (0 : ℝ) 1) = volume.restrict (Set.Ico (0 : ℝ) 1) :=
    Measure.restrict_congr_set Ico_ae_eq_Ioc.symm
  have h2 : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S ∩ Set.Ioc (0 : ℝ) 1) =
      volume.restrict (Set.Ioc (0 : ℝ) 1) (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S) := by
    rw [Measure.restrict_apply (hS.preimage AddCircle.measurable_mk')]
  have h3 : volume (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S ∩ Set.Ico (0 : ℝ) 1) =
      volume.restrict (Set.Ico (0 : ℝ) 1) (((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' S) := by
    rw [Measure.restrict_apply (hS.preimage AddCircle.measurable_mk')]
  rw [h2, h3, hrestrict]

@[category API, AMS 42]
private lemma equivIco_coe_eq_fract (y : ℝ) :
    (AddCircle.equivIco (1 : ℝ) 0 (y : AddCircle (1 : ℝ)) : ℝ) = Int.fract y := by
  have hmem : Int.fract y ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨Int.fract_nonneg y, Int.fract_lt_one y⟩
  have hcoe : (y : AddCircle (1 : ℝ)) = ((Int.fract y : ℝ) : AddCircle (1 : ℝ)) := by
    have hy : y = Int.fract y + (⌊y⌋ : ℤ) • (1 : ℝ) := by
      simp only [Int.fract, zsmul_eq_mul, mul_one]
      ring
    conv_lhs => rw [hy]
    rw [QuotientAddGroup.mk_add, QuotientAddGroup.mk_zsmul, AddCircle.coe_period, smul_zero,
      add_zero]
  rw [hcoe, AddCircle.equivIco_coe_eq hmem]

@[category API, AMS 42]
private lemma coe_mem_spikeHit_iff (v d : ℕ) (t : ℝ) :
    (t : AddCircle (1 : ℝ)) ∈ spikeHit v d ↔ Int.fract ((2 : ℝ) ^ v * t) < (2 : ℝ)⁻¹ ^ d := by
  simp only [spikeHit, Set.mem_ofPred_eq]
  have hsmul : ((2 ^ v : ℕ) • (t : AddCircle (1 : ℝ))) =
      (((2 : ℝ) ^ v * t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
    push_cast
    rfl
  rw [hsmul, equivIco_coe_eq_fract]

private def missSet (ws : List (ℕ × ℕ)) : Set ℝ :=
  ⋂ w ∈ ws, {t : ℝ | (2 : ℝ)⁻¹ ^ w.2 ≤ Int.fract ((2 : ℝ) ^ w.1 * t)}

@[category API, AMS 42]
private lemma measurableSet_missSet (ws : List (ℕ × ℕ)) : MeasurableSet (missSet ws) := by
  refine MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ => ?_
  have hf : Measurable (fun t : ℝ => Int.fract ((2 : ℝ) ^ w.1 * t)) :=
    measurable_fract.comp (measurable_const.mul measurable_id)
  exact measurableSet_Ici.preimage hf

@[category API, AMS 42]
private lemma preimage_iInter_spikeHit_compl (ws : List (ℕ × ℕ)) :
    ((↑) : ℝ → AddCircle (1 : ℝ)) ⁻¹' (⋂ w ∈ ws, (spikeHit w.1 w.2)ᶜ) = missSet ws := by
  ext t
  simp only [missSet, Set.mem_preimage, Set.mem_iInter, Set.mem_compl_iff, Set.mem_ofPred_eq,
    coe_mem_spikeHit_iff, not_lt]

@[category API, AMS 42]
private lemma biUnion_Ico_div (N : ℕ) (hN : 0 < N) (a b : ℕ) (hab : a ≤ b) :
    (⋃ k ∈ Finset.Ico a b, Set.Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) =
      Set.Ico ((a : ℝ) / N) ((b : ℝ) / N) := by
  induction b, hab using Nat.le_induction with
  | base =>
    simp
  | succ m hm ih =>
    have hIco : Finset.Ico a (m + 1) = insert m (Finset.Ico a m) := by
      ext k
      simp only [Finset.mem_Ico, Finset.mem_insert]
      omega
    rw [hIco]
    have hsplit : (⋃ k ∈ insert m (Finset.Ico a m),
        Set.Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) =
        Set.Ico ((m : ℝ) / N) (((m + 1 : ℕ) : ℝ) / N) ∪
          (⋃ k ∈ Finset.Ico a m, Set.Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) := by
      ext t
      simp only [Set.mem_iUnion, Finset.mem_insert, Set.mem_union, exists_prop]
      aesop
    rw [hsplit, ih, Set.union_comm]
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have h1 : (a : ℝ) / N ≤ (m : ℝ) / N := by gcongr
    have h2 : (m : ℝ) / N ≤ ((m + 1 : ℕ) : ℝ) / N := by
      gcongr
      exact Nat.le_succ m
    exact Set.Ico_union_Ico_eq_Ico h1 h2

@[category API, AMS 42]
private lemma pairwiseDisjoint_Ico_div (N : ℕ) (hN : 0 < N) :
    Set.PairwiseDisjoint (Set.univ : Set ℕ)
      (fun k : ℕ => Set.Ico ((k : ℝ) / N) (((k + 1 : ℕ) : ℝ) / N)) := by
  intro i _ j _ hij
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [Function.onFun, Set.disjoint_left]
  intro t hi hj
  rcases Nat.lt_or_gt_of_ne hij with hlt | hgt
  · have hle : ((i + 1 : ℕ) : ℝ) / N ≤ (j : ℝ) / N := by gcongr; exact hlt
    linarith [hi.2, hj.1]
  · have hle : ((j + 1 : ℕ) : ℝ) / N ≤ (i : ℝ) / N := by gcongr; exact hgt
    linarith [hj.2, hi.1]

@[category API, AMS 42]
private lemma volume_preimage_affine_Ico (N : ℕ) (hN : 0 < N) (k : ℕ) (S : Set ℝ) :
    volume ((fun t : ℝ => (N : ℝ) * t - k) ⁻¹' (S ∩ Set.Ico 0 1)) =
      ENNReal.ofReal ((N : ℝ)⁻¹) * volume (S ∩ Set.Ico 0 1) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcomp : (fun t : ℝ => (N : ℝ) * t - k) =
      (fun y : ℝ => y + (-(k : ℝ))) ∘ (fun t : ℝ => (N : ℝ) * t) := by
    ext t
    simp only [Function.comp_apply]
    ring
  rw [hcomp, Set.preimage_comp, Real.volume_preimage_mul_left hNpos.ne',
    MeasureTheory.measure_preimage_add_right, abs_of_pos (inv_pos.mpr hNpos)]

@[category API, AMS 42]
private lemma missSet_inter_Ico_shift (m k : ℕ) (ws : List (ℕ × ℕ)) (hm : ∀ w ∈ ws, m ≤ w.1) :
    missSet ws ∩ Set.Ico ((k : ℝ) / (2 ^ m : ℕ)) (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℕ)) =
      (fun t : ℝ => ((2 ^ m : ℕ) : ℝ) * t - k) ⁻¹'
        (missSet (ws.map (fun w => (w.1 - m, w.2))) ∩ Set.Ico 0 1) := by
  have h2m : (0 : ℝ) < (2 ^ m : ℕ) := by positivity
  ext t
  simp only [Set.mem_inter_iff, Set.mem_preimage, Set.mem_Ico]
  have hIco : ((k : ℝ) / (2 ^ m : ℕ) ≤ t ∧ t < ((k + 1 : ℕ) : ℝ) / (2 ^ m : ℕ)) ↔
      (0 ≤ ((2 ^ m : ℕ) : ℝ) * t - k ∧ ((2 ^ m : ℕ) : ℝ) * t - k < 1) := by
    rw [div_le_iff₀ h2m, lt_div_iff₀ h2m]
    push_cast
    constructor <;> intro ⟨h1, h2⟩ <;> constructor <;> linarith
  refine and_congr ?_ hIco
  simp only [missSet, Set.mem_iInter, Set.mem_ofPred_eq, List.mem_map, forall_exists_index,
    and_imp, forall_apply_eq_imp_iff₂]
  refine forall₂_congr fun w hw => ?_
  have hwm : m ≤ w.1 := hm w hw
  have hdecomp : (2 : ℝ) ^ w.1 * t =
      (2 : ℝ) ^ (w.1 - m) * (((2 ^ m : ℕ) : ℝ) * t - k) +
        (((2 ^ (w.1 - m) * k : ℕ) : ℤ) : ℝ) := by
    push_cast
    rw [mul_sub, ← mul_assoc, ← pow_add, Nat.sub_add_cancel hwm]
    ring
  rw [hdecomp, Int.fract_add_intCast]

@[category API, AMS 42]
private lemma volume_missSet_inter_Ico_div (m a b : ℕ) (hab : a ≤ b)
    (ws : List (ℕ × ℕ)) (hm : ∀ w ∈ ws, m ≤ w.1) :
    volume (missSet ws ∩ Set.Ico ((a : ℝ) / (2 ^ m : ℕ)) ((b : ℝ) / (2 ^ m : ℕ))) =
      ENNReal.ofReal (((b - a : ℕ) : ℝ) / (2 : ℝ) ^ m) *
        volume (missSet (ws.map (fun w => (w.1 - m, w.2))) ∩ Set.Ico 0 1) := by
  have hN : 0 < 2 ^ m := pow_pos (by decide) m
  have hsplit : missSet ws ∩ Set.Ico ((a : ℝ) / (2 ^ m : ℕ)) ((b : ℝ) / (2 ^ m : ℕ)) =
      ⋃ k ∈ Finset.Ico a b,
        (missSet ws ∩ Set.Ico ((k : ℝ) / (2 ^ m : ℕ)) (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℕ))) := by
    rw [← biUnion_Ico_div (2 ^ m) hN a b hab, Set.inter_iUnion₂]
  rw [hsplit, measure_biUnion_finset]
  · calc
      ∑ k ∈ Finset.Ico a b,
          volume (missSet ws ∩ Set.Ico ((k : ℝ) / (2 ^ m : ℕ)) (((k + 1 : ℕ) : ℝ) / (2 ^ m : ℕ)))
        = ∑ _k ∈ Finset.Ico a b,
            ENNReal.ofReal (((2 ^ m : ℕ) : ℝ)⁻¹) *
              volume (missSet (ws.map (fun w => (w.1 - m, w.2))) ∩ Set.Ico 0 1) := by
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [missSet_inter_Ico_shift m k ws hm, volume_preimage_affine_Ico (2 ^ m) hN k]
      _ = ((Finset.Ico a b).card : ℝ≥0∞) *
            (ENNReal.ofReal (((2 ^ m : ℕ) : ℝ)⁻¹) *
              volume (missSet (ws.map (fun w => (w.1 - m, w.2))) ∩ Set.Ico 0 1)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (((b - a : ℕ) : ℝ) / (2 : ℝ) ^ m) *
            volume (missSet (ws.map (fun w => (w.1 - m, w.2))) ∩ Set.Ico 0 1) := by
          rw [Nat.card_Ico, ← mul_assoc, ← ENNReal.ofReal_natCast,
            ← ENNReal.ofReal_mul (Nat.cast_nonneg (b - a))]
          congr 2
          push_cast
          rw [div_eq_mul_inv]
  · intro i _ j _ hij
    exact (pairwiseDisjoint_Ico_div (2 ^ m) hN (Set.mem_univ i) (Set.mem_univ j) hij).mono
      Set.inter_subset_right Set.inter_subset_right
  · intro k _
    exact (measurableSet_missSet ws).inter measurableSet_Ico

@[category API, AMS 42]
private lemma volume_missSet_Ico_zero_one :
    ∀ (ws : List (ℕ × ℕ)),
      (∀ w ∈ ws, 1 ≤ w.2) →
      ws.Pairwise (fun a b => a.1 + a.2 ≤ b.1) →
      volume (missSet ws ∩ Set.Ico (0 : ℝ) 1) =
        ENNReal.ofReal ((ws.map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod)
  | [], _, _ => by
    simp [missSet, Real.volume_Ico]
  | (v, d) :: rest, hpos, hord => by
    rw [List.pairwise_cons] at hord
    obtain ⟨hhead, htail⟩ := hord
    have hrest_pos : ∀ w ∈ rest, 1 ≤ w.2 := fun w hw => hpos w (List.mem_cons_of_mem _ hw)
    have hall_v : ∀ w ∈ (v, d) :: rest, v ≤ w.1 := by
      intro w hw
      rcases List.mem_cons.mp hw with rfl | hwr
      · exact le_rfl
      · have := hhead w hwr
        omega
    -- Step 1: Shift by `2^v`, reducing `(v, d) :: rest` to `(0, d) :: rest₁`.
    have hstep1 : volume (missSet ((v, d) :: rest) ∩ Set.Ico (0 : ℝ) 1) =
        volume (missSet (((v, d) :: rest).map (fun w => (w.1 - v, w.2))) ∩ Set.Ico (0 : ℝ) 1) := by
      have hIco : Set.Ico (0 : ℝ) 1 =
          Set.Ico (((0 : ℕ) : ℝ) / (2 ^ v : ℕ)) (((2 ^ v : ℕ) : ℝ) / (2 ^ v : ℕ)) := by
        simp
      conv_lhs => rw [hIco]
      rw [volume_missSet_inter_Ico_div v 0 (2 ^ v) (Nat.zero_le _) ((v, d) :: rest) hall_v]
      have hcoef : (((2 ^ v - 0 : ℕ) : ℝ) / (2 : ℝ) ^ v) = 1 := by
        simp
      rw [hcoef, ENNReal.ofReal_one, one_mul]
    set rest₁ : List (ℕ × ℕ) := rest.map (fun w => (w.1 - v, w.2))
    have hmap_cons : ((v, d) :: rest).map (fun w => (w.1 - v, w.2)) = (0, d) :: rest₁ := by
      simp [rest₁]
    rw [hstep1, hmap_cons]
    -- Step 2: Strip the head `(0, d)` on `[0, 1)`, restricting to `[1 / 2^d, 1)`.
    have hstrip : missSet ((0, d) :: rest₁) ∩ Set.Ico (0 : ℝ) 1 =
        missSet rest₁ ∩ Set.Ico (((1 : ℕ) : ℝ) / (2 ^ d : ℕ)) (((2 ^ d : ℕ) : ℝ) / (2 ^ d : ℕ)) := by
      have h2d_ne : ((2 ^ d : ℕ) : ℝ) ≠ 0 := by positivity
      ext t
      simp only [missSet, Set.mem_inter_iff, Set.mem_iInter, List.mem_cons, Set.mem_ofPred_eq,
        Set.mem_Ico]
      rw [div_self h2d_ne]
      constructor
      · rintro ⟨hall, ht0, ht1⟩
        have h0 := hall (0, d) (Or.inl rfl)
        simp only [pow_zero, one_mul] at h0
        rw [Int.fract_eq_self.mpr ⟨ht0, ht1⟩] at h0
        refine ⟨fun w hw => hall w (Or.inr hw), ?_, ht1⟩
        push_cast
        simpa [one_div, inv_pow] using h0
      · rintro ⟨hrest, htlo, ht1⟩
        have ht0 : 0 ≤ t := le_trans (by positivity) htlo
        refine ⟨?_, ht0, ht1⟩
        intro w hw
        rcases hw with rfl | hwr
        · simp only [pow_zero, one_mul]
          rw [Int.fract_eq_self.mpr ⟨ht0, ht1⟩]
          push_cast at htlo
          simpa [one_div, inv_pow] using htlo
        · exact hrest w hwr
    rw [hstrip]
    -- Step 3: Shift `rest₁` by `2^d` on `[1 / 2^d, 2^d / 2^d)`.
    have hrest₁_d : ∀ w ∈ rest₁, d ≤ w.1 := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
      have := hhead u hu
      omega
    have h1_le_2d : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
    rw [volume_missSet_inter_Ico_div d 1 (2 ^ d) h1_le_2d rest₁ hrest₁_d]
    -- Step 4: Apply IH to `rest₂ = rest₁.map (· - d)` (which has the same length as `rest`).
    set rest₂ : List (ℕ × ℕ) := rest₁.map (fun w => (w.1 - d, w.2))
    have hrest₂_pos : ∀ w ∈ rest₂, 1 ≤ w.2 := by
      intro w hw
      rcases List.mem_map.mp hw with ⟨u, hu, rfl⟩
      rcases List.mem_map.mp hu with ⟨z, hz, rfl⟩
      exact hrest_pos z hz
    have hrest₂_ord : rest₂.Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
      have hcomp : rest₂ = rest.map (fun w => (w.1 - (v + d), w.2)) := by
        simp [rest₂, rest₁, List.map_map, Function.comp_def, Nat.sub_sub]
      rw [hcomp, List.pairwise_map]
      refine List.Pairwise.imp_of_mem ?_ htail
      intro a b ha hb hab
      have hva : v + d ≤ a.1 := hhead a ha
      have hvb : v + d ≤ b.1 := hhead b hb
      omega
    have hih := volume_missSet_Ico_zero_one rest₂ hrest₂_pos hrest₂_ord
    rw [hih]
    have hfactor : (((2 ^ d - 1 : ℕ) : ℝ) / (2 : ℝ) ^ d) = 1 - (2 : ℝ)⁻¹ ^ d := by
      rw [Nat.cast_sub h1_le_2d, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        sub_div, div_self (by positivity : (2 : ℝ) ^ d ≠ 0), one_div, inv_pow]
    have hfactor_nonneg : 0 ≤ 1 - (2 : ℝ)⁻¹ ^ d := by
      rw [← hfactor]
      positivity
    have hprod_eq : (rest₂.map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod =
        (rest.map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod := by
      simp [rest₂, rest₁, List.map_map, Function.comp_def]
    rw [hfactor, hprod_eq, ← ENNReal.ofReal_mul hfactor_nonneg]
    simp only [List.map_cons, List.prod_cons]
termination_by ws => ws.length
decreasing_by
  simp

/-- Exact product measure for finite intersections of complements of `spikeHit` on
pairwise disjoint ordered bit windows `(a_i, d_i)` with `a_i + d_i ≤ a_{i+1}`. -/
@[category API, AMS 42]
theorem haarAddCircle_iInter_spikeHit_compl
    (ws : List (ℕ × ℕ))
    (hpos : ∀ w ∈ ws, 1 ≤ w.2)
    (hord : ws.Pairwise (fun a b => a.1 + a.2 ≤ b.1)) :
    AddCircle.haarAddCircle (T := 1) (⋂ w ∈ ws, (spikeHit w.1 w.2)ᶜ) =
      ENNReal.ofReal ((ws.map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod) := by
  have hmeas : MeasurableSet (⋂ w ∈ ws, (spikeHit w.1 w.2)ᶜ) :=
    MeasurableSet.iInter fun w => MeasurableSet.iInter fun _ =>
      (measurableSet_spikeHit w.1 w.2).compl
  rw [haarAddCircle_eq_volume_Ico hmeas, preimage_iInter_spikeHit_compl]
  exact volume_missSet_Ico_zero_one ws hpos hord

/-- Elementary Bernoulli bound: `(1 - p)^n ≤ 1 / (1 + n * p)` for `0 ≤ p ≤ 1`. -/
@[category API, AMS 42]
lemma one_sub_pow_le_inv_one_add_mul {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n ≤ 1 / (1 + (n : ℝ) * p) := by
  have hmain : ∀ k : ℕ, (1 - p) ^ k * (1 + (k : ℝ) * p) ≤ 1 := by
    intro k
    induction k with
    | zero =>
      simp
    | succ k ih =>
      have h1p : 0 ≤ 1 - p := sub_nonneg.mpr hp1
      have hpow : 0 ≤ (1 - p) ^ k := pow_nonneg h1p k
      have hstep : (1 - p) * (1 + ((k + 1 : ℕ) : ℝ) * p) ≤ 1 + (k : ℝ) * p := by
        push_cast
        nlinarith [sq_nonneg p]
      calc
        (1 - p) ^ (k + 1) * (1 + ((k + 1 : ℕ) : ℝ) * p)
          = (1 - p) ^ k * ((1 - p) * (1 + ((k + 1 : ℕ) : ℝ) * p)) := by ring
        _ ≤ (1 - p) ^ k * (1 + (k : ℝ) * p) := mul_le_mul_of_nonneg_left hstep hpow
        _ ≤ 1 := ih
  rw [le_div_iff₀ (by positivity)]
  exact hmain n

end -- DyadicIndep.lean

section -- FourierBase.lean

open MeasureTheory AddCircle Filter Finset
open scoped ENNReal

/- ## 1. Haar Measure and Canonical Coordinate on `AddCircle (1 : ℝ)` -/

/-- Canonical coordinate in `[0, 1)` of `x : AddCircle (1 : ℝ)`. -/
noncomputable def circleCoord (x : AddCircle (1 : ℝ)) : ℝ :=
  (AddCircle.equivIco (1 : ℝ) 0 x : ℝ)

/-- On `AddCircle (1 : ℝ)`, normalized Haar measure coincides with `volume`. -/
@[category API, AMS 42]
lemma haarAddCircle_one_eq_volume :
    (AddCircle.haarAddCircle (T := (1 : ℝ))) = MeasureTheory.volume := by
  rw [AddCircle.volume_eq_smul_haarAddCircle, ENNReal.ofReal_one, one_smul]

@[category API, AMS 42]
lemma circleCoord_mem_Ico (x : AddCircle (1 : ℝ)) :
    0 ≤ circleCoord x ∧ circleCoord x < 1 := by
  simpa [circleCoord] using (AddCircle.equivIco (1 : ℝ) 0 x).2

@[category API, AMS 42]
lemma circleCoord_coe (t : ℝ) :
    circleCoord (t : AddCircle (1 : ℝ)) = Int.fract t := by
  have hmem : Int.fract t ∈ Set.Ico (0 : ℝ) (0 + 1) := by
    rw [zero_add]
    exact ⟨Int.fract_nonneg t, Int.fract_lt_one t⟩
  have hcoe : (t : AddCircle (1 : ℝ)) = ((Int.fract t : ℝ) : AddCircle (1 : ℝ)) := by
    rw [QuotientAddGroup.eq]
    rw [AddSubgroup.mem_zmultiples_iff]
    refine ⟨-⌊t⌋, ?_⟩
    rw [Int.fract, zsmul_eq_mul, Int.cast_neg]
    ring
  rw [circleCoord, hcoe, AddCircle.equivIco_coe_eq hmem]

@[category API, AMS 42]
lemma measurable_circleCoord : Measurable circleCoord :=
  measurable_subtype_coe.comp (AddCircle.measurableEquivIco (1 : ℝ) 0).measurable

/- ## 2. Measure-Preserving Positive Dilations on `AddCircle (1 : ℝ)` -/

/-- Dilation `x ↦ m • x` preserves `haarAddCircle (T := 1)` for `m ≥ 1`. -/
@[category API, AMS 42]
theorem measurePreserving_nsmul_haarAddCircle {m : ℕ} (hm : 0 < m) :
    MeasureTheory.MeasurePreserving (fun x : AddCircle (1 : ℝ) => m • x)
      (AddCircle.haarAddCircle (T := 1)) (AddCircle.haarAddCircle (T := 1)) := by
  let φ : AddCircle (1 : ℝ) →+ AddCircle (1 : ℝ) :=
    { toFun := fun x => m • x
      map_zero' := nsmul_zero m
      map_add' := fun x y => smul_add m x y }
  have hcont : Continuous φ := continuous_nsmul m
  have hsurj : Function.Surjective φ := by
    intro y
    induction y using QuotientAddGroup.induction_on with
    | H t =>
      refine ⟨((t / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)), ?_⟩
      show m • ((t / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) = (t : AddCircle (1 : ℝ))
      rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul]
      have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
      rw [mul_div_cancel₀ t hm0]
  exact φ.measurePreserving (μ := AddCircle.haarAddCircle (T := 1))
    (ν := AddCircle.haarAddCircle (T := 1)) hcont hsurj rfl

/-- Scaling integral invariance on `AddCircle 1` for `m ≥ 1`. -/
@[category API, AMS 42]
theorem integral_comp_nsmul_haarAddCircle {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {m : ℕ} (hm : 0 < m) {g : AddCircle (1 : ℝ) → E}
    (hg : MeasureTheory.Integrable g (AddCircle.haarAddCircle (T := 1))) :
    ∫ x, g (m • x) ∂(AddCircle.haarAddCircle (T := 1)) =
      ∫ x, g x ∂(AddCircle.haarAddCircle (T := 1)) := by
  have hmp := measurePreserving_nsmul_haarAddCircle hm
  have h := MeasureTheory.integral_map (μ := AddCircle.haarAddCircle (T := 1))
    (φ := fun x : AddCircle (1 : ℝ) => m • x) hmp.measurable.aemeasurable
    (hmp.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hmp.map_eq] at h
  exact h.symm

/-- `eLpNorm` invariance under positive integer dilations on `AddCircle (1 : ℝ)`. -/
@[category API, AMS 42]
theorem eLpNorm_comp_nsmul_haarAddCircle {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : 0 < m) {g : AddCircle (1 : ℝ) → E}
    (hg : MeasureTheory.AEStronglyMeasurable g (AddCircle.haarAddCircle (T := 1))) (p : ℝ≥0∞) :
    MeasureTheory.eLpNorm (fun x : AddCircle (1 : ℝ) => g (m • x)) p
        (AddCircle.haarAddCircle (T := 1)) =
      MeasureTheory.eLpNorm g p (AddCircle.haarAddCircle (T := 1)) :=
  MeasureTheory.eLpNorm_comp_measurePreserving hg (measurePreserving_nsmul_haarAddCircle hm)

/-- `MemLp` preservation under positive integer dilations on `AddCircle (1 : ℝ)`. -/
@[category API, AMS 42]
theorem memLp_comp_nsmul_haarAddCircle {E : Type*} [NormedAddCommGroup E]
    {m : ℕ} (hm : 0 < m) {g : AddCircle (1 : ℝ) → E} {p : ℝ≥0∞}
    (hg : MeasureTheory.MemLp g p (AddCircle.haarAddCircle (T := 1))) :
    MeasureTheory.MemLp (fun x : AddCircle (1 : ℝ) => g (m • x)) p
      (AddCircle.haarAddCircle (T := 1)) :=
  hg.comp_measurePreserving (measurePreserving_nsmul_haarAddCircle hm)

/-- Pulling back a full-measure property along a sequence of positive dilations. -/
@[category API, AMS 42]
theorem ae_forall_nsmul_of_ae {P : AddCircle (1 : ℝ) → Prop}
    (hP : ∀ᵐ x ∂(AddCircle.haarAddCircle (T := 1)), P x)
    {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := 1)), ∀ k, P (n k • x) :=
  ae_all_iff.mpr fun k =>
    (measurePreserving_nsmul_haarAddCircle (hn k)).quasiMeasurePreserving.ae hP

/-- `Lp.toLp` representative transfer along a sequence of positive dilations. -/
@[category API, AMS 42]
theorem ae_forall_toLp_nsmul_eq {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MeasureTheory.MemLp g 2 (AddCircle.haarAddCircle (T := 1)))
    {n : ℕ → ℕ} (hn : ∀ k, 0 < n k) :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := 1)), ∀ k, (hg.toLp g) (n k • x) = g (n k • x) :=
  ae_forall_nsmul_of_ae hg.coeFn_toLp hn

/- ## 3. Fourier Coefficients of Dilated Functions -/

/-- Fourier coefficient of `x ↦ g (m • x)` at a multiple `m * q` of `m`. -/
@[category API, AMS 42]
theorem fourierCoeff_comp_nsmul_mul {m : ℕ} (hm : 0 < m) {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MeasureTheory.Integrable g (AddCircle.haarAddCircle (T := 1))) (q : ℤ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) ((m : ℤ) * q) = fourierCoeff g q := by
  have hfun : (fun x : AddCircle (1 : ℝ) =>
      fourier (-((m : ℤ) * q)) x • g (m • x)) =
      (fun x : AddCircle (1 : ℝ) => (fun y => fourier (-q) y • g y) (m • x)) := by
    ext x
    congr 1
    simp only [fourier_apply]
    congr 1
    rw [show -((m : ℤ) * q) = (-q) * (m : ℤ) by ring, mul_zsmul, natCast_zsmul]
  rw [fourierCoeff, hfun]
  exact integral_comp_nsmul_haarAddCircle hm (hg.fourier_smul (-q))

/-- Fourier coefficient of `x ↦ g (m • x)` vanishes at frequencies not divisible by `m`. -/
@[category API, AMS 42]
theorem fourierCoeff_comp_nsmul_of_not_dvd {m : ℕ} (hm : 0 < m) {g : AddCircle (1 : ℝ) → ℂ}
    (_hg : MeasureTheory.Integrable g (AddCircle.haarAddCircle (T := 1))) {r : ℤ}
    (hr : ¬ ((m : ℤ) ∣ r)) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r = 0 := by
  let a : AddCircle (1 : ℝ) := ((1 / (m : ℝ) : ℝ) : AddCircle (1 : ℝ))
  have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hma : m • a = 0 := by
    change m • ((1 / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0
    rw [← QuotientAddGroup.mk_nsmul, nsmul_eq_mul, mul_one_div_cancel hm0,
      QuotientAddGroup.eq_zero_iff]
    exact AddSubgroup.mem_zmultiples 1
  have hshift :
      fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r =
        fourier (-r) a * fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r := by
    calc
      fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r
          = ∫ x : AddCircle (1 : ℝ), fourier (-r) (x + a) • g (m • (x + a))
              ∂(AddCircle.haarAddCircle (T := 1)) := by
            unfold fourierCoeff
            exact (integral_add_right_eq_self
              (μ := AddCircle.haarAddCircle (T := 1))
              (fun x : AddCircle (1 : ℝ) => fourier (-r) x • g (m • x)) a).symm
      _ = ∫ x : AddCircle (1 : ℝ), fourier (-r) a * (fourier (-r) x • g (m • x))
              ∂(AddCircle.haarAddCircle (T := 1)) := by
            refine MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall fun x => ?_)
            dsimp only
            rw [smul_add, hma, add_zero]
            simp only [fourier_apply, smul_eq_mul, zsmul_add, toCircle_add, Circle.coe_mul]
            ring
      _ = fourier (-r) a * fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r :=
            MeasureTheory.integral_const_mul _ _
  have hne : fourier (-r) a ≠ 1 := by
    intro h1
    have hto : toCircle ((-r) • a) = (1 : Circle) := by
      apply Subtype.ext
      simpa [fourier_apply] using h1
    have hzero : (-r) • a = 0 :=
      AddCircle.injective_toCircle (T := (1 : ℝ)) one_ne_zero (by simpa using hto)
    change (-r) • ((1 / (m : ℝ) : ℝ) : AddCircle (1 : ℝ)) = 0 at hzero
    rw [← QuotientAddGroup.mk_zsmul, QuotientAddGroup.eq_zero_iff,
      AddSubgroup.mem_zmultiples_iff] at hzero
    rcases hzero with ⟨k, hk⟩
    rw [zsmul_eq_mul, zsmul_eq_mul, mul_one] at hk
    have hreal : (k : ℝ) * (m : ℝ) = -(r : ℝ) := by
      have hk' := congrArg (· * (m : ℝ)) hk
      rw [mul_assoc, one_div_mul_cancel hm0, mul_one] at hk'
      simpa using hk'
    have hint : k * (m : ℤ) = -r := by
      exact_mod_cast hreal
    apply hr
    refine ⟨-k, ?_⟩
    linarith
  have hmul : (1 - fourier (-r) a) * fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r = 0 := by
    calc
      (1 - fourier (-r) a) * fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r
          = fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r -
              fourier (-r) a * fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r := by ring
      _ = 0 := sub_eq_zero.mpr hshift
  exact (mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne.symm)

/-- Unified formula for Fourier coefficients of a dilated function `x ↦ g (m • x)`. -/
@[category API, AMS 42]
theorem fourierCoeff_comp_nsmul {m : ℕ} (hm : 0 < m) {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MeasureTheory.Integrable g (AddCircle.haarAddCircle (T := 1))) (r : ℤ) :
    fourierCoeff (fun x : AddCircle (1 : ℝ) => g (m • x)) r =
      if (m : ℤ) ∣ r then fourierCoeff g (r / (m : ℤ)) else 0 := by
  split_ifs with hdvd
  · rcases hdvd with ⟨q, rfl⟩
    have hm0 : (m : ℤ) ≠ 0 := Int.natCast_ne_zero.mpr hm.ne'
    rw [Int.mul_ediv_cancel_left q hm0]
    exact fourierCoeff_comp_nsmul_mul hm hg q
  · exact fourierCoeff_comp_nsmul_of_not_dvd hm hg hdvd

/- ## 4. Parseval Tail Identity for Symmetric Fourier Partial Sums -/

@[category API, AMS 42]
private lemma coeFn_sum_fourierLp_eq_ae
    (f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) (s : Finset ℤ) :
    (⇑(∑ i ∈ s, fourierCoeff f i • fourierLp (T := (1 : ℝ)) 2 i) : AddCircle (1 : ℝ) → ℂ)
      =ᵐ[AddCircle.haarAddCircle (T := 1)]
      fun x => ∑ i ∈ s, fourierCoeff f i • fourier (T := (1 : ℝ)) i x := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))] with x hx
    simp only [Finset.sum_empty]
    exact hx
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have hadd := Lp.coeFn_add (fourierCoeff f a • fourierLp (T := (1 : ℝ)) 2 a)
      (∑ i ∈ s, fourierCoeff f i • fourierLp (T := (1 : ℝ)) 2 i)
    have hsmul := Lp.coeFn_smul (fourierCoeff f a) (fourierLp (T := (1 : ℝ)) 2 a)
    have hf := coeFn_fourierLp (T := (1 : ℝ)) 2 a
    filter_upwards [hadd, hsmul, hf, ih] with x hx_add hx_smul hx_f hx_ih
    simp only [Pi.add_apply, Pi.smul_apply] at hx_add hx_smul
    rw [hx_add, hx_smul, hx_f, hx_ih, Finset.sum_insert ha]

/-- Exact Parseval tail identity for symmetric Fourier partial sums on `AddCircle (1 : ℝ)`. -/
@[category API, AMS 42]
theorem eLpNorm_sub_fourierPartial_toReal_sq
    (f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))) (N : ℕ) :
    (MeasureTheory.eLpNorm
        (⇑f - fun x => ∑ i ∈ Finset.Icc (-N : ℤ) N, fourierCoeff f i • fourier i x)
        2 (AddCircle.haarAddCircle (T := 1))).toReal ^ 2 =
      ∑' r : {r : ℤ // (N : ℤ) < |r|}, ‖fourierCoeff f r.1‖ ^ 2 := by
  classical
  let s : Finset ℤ := Finset.Icc (-N : ℤ) N
  let S : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
    ∑ i ∈ s, fourierCoeff f i • fourierLp (T := (1 : ℝ)) 2 i
  have hS_ae :
      (⇑(f - S) : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := 1)]
        (⇑f - fun x => ∑ i ∈ s, fourierCoeff f i • fourier (T := (1 : ℝ)) i x) := by
    filter_upwards [Lp.coeFn_sub f S, coeFn_sum_fourierLp_eq_ae f s] with x hx_sub hx_S
    simp only [Pi.sub_apply] at hx_sub ⊢
    rw [hx_sub, hx_S]
  have hnorm_eq :
      (MeasureTheory.eLpNorm
          (⇑f - fun x => ∑ i ∈ s, fourierCoeff f i • fourier (T := (1 : ℝ)) i x)
          2 (AddCircle.haarAddCircle (T := 1))).toReal = ‖f - S‖ := by
    rw [← MeasureTheory.eLpNorm_congr_ae hS_ae, Lp.norm_def]
  rw [hnorm_eq]
  have hrepr_sq :
      ‖f - S‖ ^ 2 = ∑' i : ℤ, ‖fourierBasis.repr (f - S) i‖ ^ 2 := by
    have h1 : HasSum (fun i : ℤ => ‖fourierBasis.repr (f - S) i‖ ^ 2)
        (‖fourierBasis.repr (f - S)‖ ^ 2) := by
      apply_mod_cast lp.hasSum_norm (by simp) (fourierBasis.repr (f - S))
    rw [← fourierBasis.repr.norm_map (f - S), ← h1.tsum_eq]
  rw [hrepr_sq]
  have hcoeff : ∀ i : ℤ,
      fourierBasis.repr (f - S) i =
        if (N : ℤ) < |i| then fourierCoeff f i else 0 := by
    intro i
    have hS_repr : fourierBasis.repr S i =
        if i ∈ s then fourierCoeff f i else 0 := by
      dsimp only [S]
      rw [map_sum]
      simp only [lp.coeFn_sum, Finset.sum_apply, map_smul, lp.coeFn_smul, Pi.smul_apply]
      have hterm : ∀ j : ℤ,
          fourierCoeff f j •
            (fourierBasis.repr (fourierLp (T := (1 : ℝ)) 2 j) i) =
            if j = i then fourierCoeff f i else 0 := by
        intro j
        have hbasis : fourierLp (T := (1 : ℝ)) 2 j = fourierBasis j := by
          rw [coe_fourierBasis]
        rw [hbasis, HilbertBasis.repr_self, lp.single_apply]
        split_ifs with hji
        · subst hji; simp
        · simp [Pi.single_eq_of_ne (Ne.symm hji)]
      simp_rw [hterm]
      rw [Finset.sum_ite_eq']
    rw [map_sub, lp.coeFn_sub, Pi.sub_apply, fourierBasis_repr, hS_repr]
    have hmem : i ∈ s ↔ ¬ ((N : ℤ) < |i|) := by
      simp only [s, Finset.mem_Icc, not_lt, abs_le]
    by_cases hN : (N : ℤ) < |i|
    · have hni : i ∉ s := by rwa [hmem, not_not]
      simp [hN, hni]
    · have hi : i ∈ s := hmem.mpr hN
      simp [hN, hi]
  have hnorm_term : ∀ i : ℤ,
      ‖fourierBasis.repr (f - S) i‖ ^ 2 =
        Set.indicator {r : ℤ | (N : ℤ) < |r|} (fun r : ℤ => ‖fourierCoeff f r‖ ^ 2) i := by
    intro i
    rw [hcoeff i]
    by_cases hN : (N : ℤ) < |i| <;> simp [Set.indicator, hN]
  simp_rw [hnorm_term]
  exact (tsum_subtype {r : ℤ | (N : ℤ) < |r|} (fun r : ℤ => ‖fourierCoeff f r‖ ^ 2)).symm

end -- FourierBase.lean

section -- Params.lean

open Filter Asymptotics

/- ## 1. Stage State and Explicit Closed-Form `ℕ`-Recursion -/

/-- State carried across stages of the construction. -/
structure StageState where
  P : ℕ
  Vmax : ℕ
  Emax : ℕ
  Omega : ℕ
  Tprev : ℕ

/-- Initial stage state at `k = 0`. -/
def stageState0 : StageState :=
  { P := 0, Vmax := 0, Emax := 0, Omega := 0, Tprev := 1 }

/-- Number of trials in stage `k` given incoming state `s`. -/
def stageTFrom (k : ℕ) (s : StageState) : ℕ :=
  max (2 ^ (k + 2) * s.Tprev) (s.P + s.Vmax + s.Emax + 2 * k + 10)

/-- Transition from stage `k` state `s` to stage `k + 1` state. -/
def stageStep (k : ℕ) (s : StageState) : StageState :=
  let T := stageTFrom k s
  let L := 160 * (1 + s.P) * 21 ^ (T - 1)
  let d := Nat.log 2 (640000 * L * T) + 1
  let D := d + 2
  let U := s.Vmax + 1
  let E := U + L * D + d + 2
  let M0 := s.Omega + 1
  let Mlast := M0 + (T - 1) * (L * D + 1)
  { P := (1 + s.P) * 21 ^ T - 1
    Vmax := U + L * D
    Emax := E
    Omega := U + Mlast + L * D
    Tprev := T }

/-- Recursive state entering stage `k`. -/
def stageState : ℕ → StageState
  | 0 => stageState0
  | k + 1 => stageStep k (stageState k)

/-- Number of trials `T_k` in stage `k`. -/
def stageT (k : ℕ) : ℕ := stageTFrom k (stageState k)

/-- Number of exponents selected before stage `k`. -/
def stageP0 (k : ℕ) : ℕ := (stageState k).P

/-- Starting exponent index of trial `t` within stage `k`. -/
def stagePtrial (k t : ℕ) : ℕ := (1 + stageP0 k) * 21 ^ t - 1

/-- Length `ℓ_{k,t}` of trial `t` within stage `k`. -/
def stageEll (k t : ℕ) : ℕ := 20 * (1 + stageP0 k) * 21 ^ t

/-- Endpoint `N_{k,t} = P_{k,t} + ℓ_{k,t}` of trial `t` within stage `k`. -/
def stageNtrial (k t : ℕ) : ℕ := stagePtrial k t + stageEll k t

/-- Number of spikes `L_k` in stage `k`. -/
def stageL (k : ℕ) : ℕ := 160 * (1 + stageP0 k) * 21 ^ (stageT k - 1)

/-- Dyadic spike depth `d_k` in stage `k`. -/
def stageD_depth (k : ℕ) : ℕ := Nat.log 2 (640000 * stageL k * stageT k) + 1

/-- Dyadic step size `D_k = d_k + 2` in stage `k`. -/
def stageD_step (k : ℕ) : ℕ := stageD_depth k + 2

/-- Base dyadic shift `U_k` in stage `k`. -/
def stageU (k : ℕ) : ℕ := (stageState k).Vmax + 1

/-- Fourier scale exponent `E_k` in stage `k`. -/
def stageE (k : ℕ) : ℕ := stageU k + stageL k * stageD_step k + stageD_depth k + 2

/-- Fourier cutoff scale `Q_k = 2 ^ E_k` in stage `k`. -/
def stageQ (k : ℕ) : ℕ := 2 ^ stageE k

/-- Base exponent `M_{k,0}` of stage `k`. -/
def stageM0 (k : ℕ) : ℕ := (stageState k).Omega + 1

/-- Starting exponent `M_{k,t}` of trial `t` in stage `k`. -/
def stageM (k t : ℕ) : ℕ := stageM0 k + t * (stageL k * stageD_step k + 1)

/- ## 2. Basic Recurrence Unfolding and Parameter Invariants -/

@[category API, AMS 42]
lemma stageState_succ_P (k : ℕ) :
    (stageState (k + 1)).P = (1 + stageP0 k) * 21 ^ stageT k - 1 := rfl

@[category API, AMS 42]
lemma stageState_succ_Vmax (k : ℕ) :
    (stageState (k + 1)).Vmax = stageU k + stageL k * stageD_step k := rfl

@[category API, AMS 42]
lemma stageState_succ_Emax (k : ℕ) :
    (stageState (k + 1)).Emax = stageE k := rfl

@[category API, AMS 42]
lemma stageState_succ_Omega (k : ℕ) :
    (stageState (k + 1)).Omega =
      stageU k + stageM k (stageT k - 1) + stageL k * stageD_step k := rfl

@[category API, AMS 42]
lemma stageState_succ_Tprev (k : ℕ) :
    (stageState (k + 1)).Tprev = stageT k := rfl

@[category API, AMS 42]
lemma stageT_ge_sum (k : ℕ) :
    (stageState k).P + (stageState k).Vmax + (stageState k).Emax + 2 * k + 10 ≤ stageT k :=
  le_max_right _ _

@[category API, AMS 42]
lemma stageT_ge_ten (k : ℕ) : 10 ≤ stageT k := by
  have h := stageT_ge_sum k
  omega

@[category API, AMS 42]
lemma stageT_pos (k : ℕ) : 1 ≤ stageT k := by
  have h := stageT_ge_ten k
  omega

@[category API, AMS 42]
lemma four_mul_stageT_le_succ (k : ℕ) : 4 * stageT k ≤ stageT (k + 1) := by
  have h1 : 2 ^ (k + 1 + 2) * (stageState (k + 1)).Tprev ≤ stageT (k + 1) := le_max_left _ _
  rw [stageState_succ_Tprev] at h1
  have hpow : 4 ≤ 2 ^ (k + 1 + 2) := by
    have : 2 ^ 2 ≤ 2 ^ (k + 1 + 2) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  exact le_trans (Nat.mul_le_mul_right (stageT k) hpow) h1

@[category API, AMS 42]
lemma stageL_pos (k : ℕ) : 1 ≤ stageL k := by
  unfold stageL
  have h1 : 1 ≤ 1 + stageP0 k := by omega
  have h2 : 1 ≤ 21 ^ (stageT k - 1) := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

@[category API, AMS 42]
lemma stageD_depth_ge_one (k : ℕ) : 1 ≤ stageD_depth k := by
  unfold stageD_depth
  omega

@[category API, AMS 42]
lemma two_pow_depth_bounds (k : ℕ) :
    640000 * stageL k * stageT k < 2 ^ stageD_depth k ∧
    2 ^ stageD_depth k ≤ 1280000 * stageL k * stageT k := by
  unfold stageD_depth
  set n := 640000 * stageL k * stageT k
  have hn_pos : 0 < n := by
    have hL := stageL_pos k
    have hT := stageT_pos k
    positivity
  constructor
  · exact Nat.lt_pow_succ_log_self (by norm_num) n
  · have hlog : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (Nat.ne_of_gt hn_pos)
    calc 2 ^ (Nat.log 2 n + 1)
        = 2 * 2 ^ Nat.log 2 n := by rw [pow_succ, mul_comm]
      _ ≤ 2 * n := Nat.mul_le_mul_left 2 hlog
      _ = 1280000 * stageL k * stageT k := by ring

@[category API, AMS 42]
lemma stageEll_pos (k t : ℕ) : 1 ≤ stageEll k t := by
  unfold stageEll
  have h1 : 1 ≤ 1 + stageP0 k := by omega
  have h2 : 1 ≤ 21 ^ t := Nat.one_le_pow _ _ (by norm_num)
  nlinarith

@[category API, AMS 42]
lemma stageEll_le_div_eight (k t : ℕ) (ht : t < stageT k) : 8 * stageEll k t ≤ stageL k := by
  unfold stageEll stageL
  have hle : t ≤ stageT k - 1 := by omega
  have hpow : 21 ^ t ≤ 21 ^ (stageT k - 1) := Nat.pow_le_pow_right (by norm_num) hle
  calc 8 * (20 * (1 + stageP0 k) * 21 ^ t)
      = 160 * (1 + stageP0 k) * 21 ^ t := by ring
    _ ≤ 160 * (1 + stageP0 k) * 21 ^ (stageT k - 1) :=
        Nat.mul_le_mul_left (160 * (1 + stageP0 k)) hpow

@[category API, AMS 42]
lemma stagePtrial_add_ell (k t : ℕ) : stagePtrial k t + stageEll k t = stagePtrial k (t + 1) := by
  unfold stagePtrial stageEll
  have hpos : 1 ≤ (1 + stageP0 k) * 21 ^ t := by
    have h1 : 1 ≤ 1 + stageP0 k := by omega
    have h2 : 1 ≤ 21 ^ t := Nat.one_le_pow _ _ (by norm_num)
    exact Nat.mul_le_mul h1 h2
  have hmul : (1 + stageP0 k) * 21 ^ (t + 1) = (1 + stageP0 k) * 21 ^ t + 20 * (1 + stageP0 k) * 21 ^ t := by
    rw [pow_succ]
    ring
  omega

@[category API, AMS 42]
lemma stageNtrial_eq_stagePtrial_succ (k t : ℕ) :
    stageNtrial k t = stagePtrial k (t + 1) :=
  stagePtrial_add_ell k t

@[category API, AMS 42]
lemma stageNtrial_le_ratio (k t : ℕ) : 20 * stageNtrial k t ≤ 21 * stageEll k t := by
  rw [stageNtrial_eq_stagePtrial_succ]
  unfold stagePtrial stageEll
  have h1 : (1 + stageP0 k) * 21 ^ (t + 1) - 1 ≤ (1 + stageP0 k) * 21 ^ (t + 1) := Nat.sub_le _ _
  calc 20 * ((1 + stageP0 k) * 21 ^ (t + 1) - 1)
      ≤ 20 * ((1 + stageP0 k) * 21 ^ (t + 1)) := Nat.mul_le_mul_left 20 h1
    _ = 21 * (20 * (1 + stageP0 k) * 21 ^ t) := by rw [pow_succ]; ring

@[category API, AMS 42]
lemma stageU_add_LD_le_succ (k : ℕ) :
    stageU k + stageL k * stageD_step k ≤ stageU (k + 1) := by
  have h : stageU (k + 1) = stageU k + stageL k * stageD_step k + 1 := rfl
  omega

@[category API, AMS 42]
lemma stageU_mono : Monotone stageU := by
  refine monotone_nat_of_le_succ fun k => ?_
  have h := stageU_add_LD_le_succ k
  omega

@[category API, AMS 42]
lemma stageU_add_LD_le_of_lt {k₁ k₂ : ℕ} (h : k₁ < k₂) :
    stageU k₁ + stageL k₁ * stageD_step k₁ ≤ stageU k₂ :=
  le_trans (stageU_add_LD_le_succ k₁) (stageU_mono (Nat.succ_le_of_lt h))

/- ## 3. Global Exponent Sequence `expSeq` and Lacunary Sequence `lacSeq` -/

@[category API, AMS 42]
lemma stagePtrial_zero (k : ℕ) : stagePtrial k 0 = stageP0 k := by
  unfold stagePtrial
  omega

@[category API, AMS 42]
lemma stagePtrial_stageT (k : ℕ) : stagePtrial k (stageT k) = stageP0 (k + 1) := rfl

@[category API, AMS 42]
lemma stagePtrial_strictMono (k : ℕ) : StrictMono (stagePtrial k) := by
  refine strictMono_nat_of_lt_succ fun t => ?_
  rw [← stagePtrial_add_ell k t]
  have h := stageEll_pos k t
  omega

@[category API, AMS 42]
lemma stageP0_zero : stageP0 0 = 0 := rfl

@[category API, AMS 42]
lemma stageP0_strictMono : StrictMono stageP0 := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  rw [← stagePtrial_zero k, ← stagePtrial_stageT k]
  exact stagePtrial_strictMono k (stageT_pos k)

@[category API, AMS 42]
theorem stageNtrial_ge_stage (k t : ℕ) : k ≤ stageNtrial k t := by
  have hk : k ≤ stageP0 k := stageP0_strictMono.id_le k
  have hpt : stageP0 k ≤ stagePtrial k t := by
    rw [← stagePtrial_zero k]
    exact (stagePtrial_strictMono k).monotone (Nat.zero_le t)
  unfold stageNtrial
  omega

@[category API, AMS 42]
lemma stageNtrial_pos (k t : ℕ) : 1 ≤ stageNtrial k t := by
  unfold stageNtrial
  have h := stageEll_pos k t
  omega

@[category API, AMS 42]
lemma exists_lt_stageP0_succ (j : ℕ) : ∃ k, j < stageP0 (k + 1) :=
  ⟨j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) (stageP0_strictMono.id_le (j + 1))⟩

/-- The unique stage `k` containing global exponent index `j`. -/
def stageOf (j : ℕ) : ℕ := Nat.find (exists_lt_stageP0_succ j)

@[category API, AMS 42]
lemma lt_stageP0_succ_stageOf (j : ℕ) : j < stageP0 (stageOf j + 1) :=
  Nat.find_spec (exists_lt_stageP0_succ j)

@[category API, AMS 42]
lemma stageP0_stageOf_le (j : ℕ) : stageP0 (stageOf j) ≤ j := by
  cases h : stageOf j with
  | zero =>
    rw [stageP0_zero]
    exact Nat.zero_le j
  | succ k =>
    have hlt : k < stageOf j := by omega
    have hmin := Nat.find_min (exists_lt_stageP0_succ j) hlt
    exact Nat.not_lt.mp hmin

@[category API, AMS 42]
lemma stageOf_eq_of_mem {k j : ℕ} (hlo : stageP0 k ≤ j) (hhi : j < stageP0 (k + 1)) :
    stageOf j = k := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : stageOf j + 1 ≤ k := hlt
    have h2 : stageP0 (stageOf j + 1) ≤ stageP0 k := stageP0_strictMono.monotone h1
    have h3 := lt_stageP0_succ_stageOf j
    omega
  · have h1 : k + 1 ≤ stageOf j := hgt
    have h2 : stageP0 (k + 1) ≤ stageP0 (stageOf j) := stageP0_strictMono.monotone h1
    have h3 := stageP0_stageOf_le j
    omega

@[category API, AMS 42]
lemma exists_lt_stagePtrial_succ (k j : ℕ) : ∃ t, j < stagePtrial k (t + 1) :=
  ⟨j, Nat.lt_of_lt_of_le (Nat.lt_succ_self j) ((stagePtrial_strictMono k).id_le (j + 1))⟩

/-- The unique trial `t` within stage `k` containing index `j` (for `stageP0 k ≤ j < stageP0 (k + 1)`). -/
def trialOf (k j : ℕ) : ℕ := Nat.find (exists_lt_stagePtrial_succ k j)

@[category API, AMS 42]
lemma lt_stagePtrial_succ_trialOf (k j : ℕ) : j < stagePtrial k (trialOf k j + 1) :=
  Nat.find_spec (exists_lt_stagePtrial_succ k j)

@[category API, AMS 42]
lemma stagePtrial_trialOf_le {k j : ℕ} (hlo : stageP0 k ≤ j) :
    stagePtrial k (trialOf k j) ≤ j := by
  cases h : trialOf k j with
  | zero =>
    rw [stagePtrial_zero]
    exact hlo
  | succ t =>
    have hlt : t < trialOf k j := by omega
    have hmin := Nat.find_min (exists_lt_stagePtrial_succ k j) hlt
    exact Nat.not_lt.mp hmin

@[category API, AMS 42]
lemma trialOf_lt_stageT {k j : ℕ} (hlo : stageP0 k ≤ j) (hhi : j < stageP0 (k + 1)) :
    trialOf k j < stageT k := by
  have h1 : stagePtrial k (trialOf k j) ≤ j := stagePtrial_trialOf_le hlo
  have h2 : j < stagePtrial k (stageT k) := by rwa [stagePtrial_stageT]
  exact (stagePtrial_strictMono k).lt_iff_lt.mp (lt_of_le_of_lt h1 h2)

@[category API, AMS 42]
lemma trialOf_eq_of_mem {k t j : ℕ} (hlo : stagePtrial k t ≤ j)
    (hhi : j < stagePtrial k (t + 1)) :
    trialOf k j = t := by
  have hP0 : stageP0 k ≤ j := by
    have h0 : stageP0 k ≤ stagePtrial k t := by
      rw [← stagePtrial_zero k]
      exact (stagePtrial_strictMono k).monotone (Nat.zero_le t)
    exact le_trans h0 hlo
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have h1 : trialOf k j + 1 ≤ t := hlt
    have h2 : stagePtrial k (trialOf k j + 1) ≤ stagePtrial k t :=
      (stagePtrial_strictMono k).monotone h1
    have h3 := lt_stagePtrial_succ_trialOf k j
    omega
  · have h1 : t + 1 ≤ trialOf k j := hgt
    have h2 : stagePtrial k (t + 1) ≤ stagePtrial k (trialOf k j) :=
      (stagePtrial_strictMono k).monotone h1
    have h3 := stagePtrial_trialOf_le hP0
    omega

/-- Global exponent sequence `m : ℕ → ℕ`. -/
def expSeq (j : ℕ) : ℕ :=
  let k := stageOf j
  let t := trialOf k j
  stageM k t + (j - stagePtrial k t) * stageD_step k

/-- Dyadic lacunary sequence `n j = 2 ^ m j`. -/
def lacSeq (j : ℕ) : ℕ := 2 ^ expSeq j

@[category API, AMS 42]
theorem expSeq_trial_eq {k t r : ℕ} (ht : t < stageT k) (hr : r < stageEll k t) :
    expSeq (stagePtrial k t + r) = stageM k t + r * stageD_step k := by
  set j := stagePtrial k t + r
  have hP0_le : stageP0 k ≤ j := by
    have h0 : stageP0 k ≤ stagePtrial k t := by
      rw [← stagePtrial_zero k]
      exact (stagePtrial_strictMono k).monotone (Nat.zero_le t)
    omega
  have hj_lt_next_trial : j < stagePtrial k (t + 1) := by
    rw [← stagePtrial_add_ell k t]
    omega
  have hj_lt_P0_succ : j < stageP0 (k + 1) := by
    rw [← stagePtrial_stageT k]
    exact lt_of_lt_of_le hj_lt_next_trial ((stagePtrial_strictMono k).monotone (Nat.succ_le_of_lt ht))
  have hk : stageOf j = k := stageOf_eq_of_mem hP0_le hj_lt_P0_succ
  have ht_eq : trialOf k j = t := trialOf_eq_of_mem (Nat.le_add_right _ _) hj_lt_next_trial
  dsimp only [expSeq]
  rw [hk, ht_eq]
  simp [j]

@[category API, AMS 42]
theorem expSeq_pos (j : ℕ) : 1 ≤ expSeq j := by
  dsimp only [expSeq, stageM, stageM0]
  omega

@[category API, AMS 42]
theorem lacSeq_pos (j : ℕ) : 1 ≤ lacSeq j := by
  unfold lacSeq
  exact Nat.one_le_two_pow

@[category API, AMS 42]
theorem expSeq_strictMono : StrictMono expSeq := by
  refine strictMono_nat_of_lt_succ fun j => ?_
  set k := stageOf j
  set t := trialOf k j
  have hP0_le : stageP0 k ≤ j := stageP0_stageOf_le j
  have hj_lt_P0 : j < stageP0 (k + 1) := lt_stageP0_succ_stageOf j
  have hPt_le : stagePtrial k t ≤ j := stagePtrial_trialOf_le hP0_le
  have hj_lt_Pt : j < stagePtrial k (t + 1) := lt_stagePtrial_succ_trialOf k j
  have ht_lt : t < stageT k := trialOf_lt_stageT hP0_le hj_lt_P0
  set r := j - stagePtrial k t
  have hj_eq : j = stagePtrial k t + r := (Nat.add_sub_of_le hPt_le).symm
  have hr_lt : r < stageEll k t := by
    have hadd := stagePtrial_add_ell k t
    omega
  have hexp_j : expSeq j = stageM k t + r * stageD_step k := by
    conv_lhs => rw [hj_eq]
    exact expSeq_trial_eq ht_lt hr_lt
  by_cases hr1 : r + 1 < stageEll k t
  · have hj1_eq : j + 1 = stagePtrial k t + (r + 1) := by omega
    have hexp_j1 : expSeq (j + 1) = stageM k t + (r + 1) * stageD_step k := by
      conv_lhs => rw [hj1_eq]
      exact expSeq_trial_eq ht_lt hr1
    rw [hexp_j, hexp_j1]
    have hD : 1 ≤ stageD_step k := by unfold stageD_step; omega
    nlinarith
  · have hr_eq : r + 1 = stageEll k t := by omega
    have hj1_eq : j + 1 = stagePtrial k (t + 1) := by
      have hadd := stagePtrial_add_ell k t
      omega
    have hr_lt_L : r < stageL k := by
      have h8 := stageEll_le_div_eight k t ht_lt
      omega
    by_cases ht1 : t + 1 < stageT k
    · have hexp_j1 : expSeq (j + 1) = stageM k (t + 1) := by
        have h := expSeq_trial_eq ht1 (stageEll_pos k (t + 1))
        simpa [hj1_eq] using h
      rw [hexp_j, hexp_j1]
      unfold stageM
      have hmul : r * stageD_step k ≤ stageL k * stageD_step k :=
        Nat.mul_le_mul_right _ (le_of_lt hr_lt_L)
      have hstep : (t + 1) * (stageL k * stageD_step k + 1) =
          t * (stageL k * stageD_step k + 1) + stageL k * stageD_step k + 1 := by ring
      omega
    · have ht_eq : t = stageT k - 1 := by omega
      have hj1_P0 : j + 1 = stagePtrial (k + 1) 0 + 0 := by
        rw [hj1_eq, show t + 1 = stageT k by omega, stagePtrial_stageT, stagePtrial_zero]
        omega
      have hexp_j1 : expSeq (j + 1) = stageM0 (k + 1) := by
        have h := expSeq_trial_eq (k := k + 1) (t := 0) (r := 0)
          (stageT_pos (k + 1)) (stageEll_pos (k + 1) 0)
        rw [← hj1_P0] at h
        simpa [stageM] using h
      rw [hexp_j, hexp_j1, ht_eq]
      have hOm : stageM0 (k + 1) =
          stageU k + stageM k (stageT k - 1) + stageL k * stageD_step k + 1 := rfl
      have hmul : r * stageD_step k ≤ stageL k * stageD_step k :=
        Nat.mul_le_mul_right _ (le_of_lt hr_lt_L)
      omega

@[category API, AMS 42]
theorem isLacunary_lacSeq : IsLacunary lacSeq := by
  refine ⟨(3 : ℝ) / 2, by norm_num, Filter.Eventually.of_forall fun j => ?_⟩
  have hlt : expSeq j < expSeq (j + 1) := expSeq_strictMono (Nat.lt_succ_self j)
  have hpow : 2 * lacSeq j ≤ lacSeq (j + 1) := by
    unfold lacSeq
    calc 2 * 2 ^ expSeq j
        = 2 ^ (expSeq j + 1) := by rw [pow_succ, mul_comm]
      _ ≤ 2 ^ expSeq (j + 1) := Nat.pow_le_pow_right (by norm_num) hlt
  have hpos : (0 : ℝ) < (lacSeq j : ℝ) := by
    have := lacSeq_pos j
    exact_mod_cast (show 0 < lacSeq j by omega)
  have hpowR : (2 : ℝ) * (lacSeq j : ℝ) ≤ (lacSeq (j + 1) : ℝ) := by
    exact_mod_cast hpow
  linarith

/- ## 4. Ordered Central Digit Windows and Stage Failure Product Bound -/

/-- Central digit windows for trial `(k, t)`: `(U_k + M_{k,t} + h * D_k, d_k)` for
`h ∈ [ℓ_{k,t} - 1, L_k)`. -/
def trialCentralWindows (k t : ℕ) : List (ℕ × ℕ) :=
  (List.range (stageL k - (stageEll k t - 1))).map fun i =>
    (stageU k + stageM k t + (stageEll k t - 1 + i) * stageD_step k, stageD_depth k)

/-- All central digit windows for stage `k`, ordered lexicographically by `(t, h)`. -/
def stageCentralWindows (k : ℕ) : List (ℕ × ℕ) :=
  (List.range (stageT k)).flatMap (trialCentralWindows k)

/-- Ordered list of all central digit windows `(U_k + M_{k,t} + h * D_k, d_k)`
for `k ∈ [K, K + M)`. -/
def centralWindows (K M : ℕ) : List (ℕ × ℕ) :=
  (List.range M).flatMap (fun i => stageCentralWindows (K + i))

@[category API, AMS 42]
lemma mem_trialCentralWindows_iff {k t : ℕ} {w : ℕ × ℕ} :
    w ∈ trialCentralWindows k t ↔
      ∃ h ∈ Finset.Ico (stageEll k t - 1) (stageL k),
        w = (stageU k + stageM k t + h * stageD_step k, stageD_depth k) := by
  unfold trialCentralWindows
  simp only [List.mem_map, List.mem_range, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, rfl⟩
    exact ⟨stageEll k t - 1 + i, ⟨by omega, by omega⟩, rfl⟩
  · rintro ⟨h, ⟨hlo, hhi⟩, rfl⟩
    refine ⟨h - (stageEll k t - 1), by omega, ?_⟩
    have : stageEll k t - 1 + (h - (stageEll k t - 1)) = h := by omega
    rw [this]

@[category API, AMS 42]
lemma mem_stageCentralWindows_iff {k : ℕ} {w : ℕ × ℕ} :
    w ∈ stageCentralWindows k ↔
      ∃ t < stageT k, ∃ h ∈ Finset.Ico (stageEll k t - 1) (stageL k),
        w = (stageU k + stageM k t + h * stageD_step k, stageD_depth k) := by
  unfold stageCentralWindows
  simp only [List.mem_flatMap, List.mem_range, mem_trialCentralWindows_iff]

@[category API, AMS 42]
lemma mem_centralWindows_iff {K M : ℕ} {w : ℕ × ℕ} :
    w ∈ centralWindows K M ↔
      ∃ k ∈ Finset.Ico K (K + M), ∃ t < stageT k,
        ∃ h ∈ Finset.Ico (stageEll k t - 1) (stageL k),
          w = (stageU k + stageM k t + h * stageD_step k, stageD_depth k) := by
  unfold centralWindows
  simp only [List.mem_flatMap, List.mem_range, mem_stageCentralWindows_iff, Finset.mem_Ico]
  constructor
  · rintro ⟨i, hi, t, ht, h, hh, rfl⟩
    exact ⟨K + i, ⟨by omega, by omega⟩, t, ht, h, hh, rfl⟩
  · rintro ⟨k, ⟨hklo, hkhi⟩, t, ht, h, hh, rfl⟩
    refine ⟨k - K, by omega, ?_⟩
    have hk : K + (k - K) = k := by omega
    rw [hk]
    exact ⟨t, ht, h, hh, rfl⟩

@[category API, AMS 42]
lemma centralWindows_pos (K M : ℕ) : ∀ w ∈ centralWindows K M, 1 ≤ w.2 := by
  intro w hw
  rw [mem_centralWindows_iff] at hw
  rcases hw with ⟨k, -, t, -, h, -, rfl⟩
  exact stageD_depth_ge_one k

@[category API, AMS 42]
private lemma trialCentralWindows_bounds {k t : ℕ} {w : ℕ × ℕ}
    (hw : w ∈ trialCentralWindows k t) :
    stageU k + stageM k t ≤ w.1 ∧ w.1 + w.2 ≤ stageU k + stageM k t + stageL k * stageD_step k := by
  rw [mem_trialCentralWindows_iff] at hw
  rcases hw with ⟨h, hh, rfl⟩
  rw [Finset.mem_Ico] at hh
  constructor
  · omega
  · have h1 : (h + 1) * stageD_step k ≤ stageL k * stageD_step k :=
      Nat.mul_le_mul_right _ (Nat.succ_le_of_lt hh.2)
    have h2 : h * stageD_step k + stageD_depth k ≤ (h + 1) * stageD_step k := by
      unfold stageD_step
      have : (h + 1) * (stageD_depth k + 2) = h * (stageD_depth k + 2) + stageD_depth k + 2 := by
        ring
      omega
    omega

@[category API, AMS 42]
private lemma trialCentralWindows_pairwise (k t : ℕ) :
    (trialCentralWindows k t).Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  unfold trialCentralWindows
  rw [List.pairwise_map]
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j _ _ hij
  have h1 : (stageEll k t - 1 + i + 1) * stageD_step k ≤
      (stageEll k t - 1 + j) * stageD_step k :=
    Nat.mul_le_mul_right _ (by omega)
  have h2 : (stageEll k t - 1 + i) * stageD_step k + stageD_depth k ≤
      (stageEll k t - 1 + i + 1) * stageD_step k := by
    unfold stageD_step
    have : (stageEll k t - 1 + i + 1) * (stageD_depth k + 2) =
        (stageEll k t - 1 + i) * (stageD_depth k + 2) + stageD_depth k + 2 := by ring
    omega
  omega

@[category API, AMS 42]
private lemma stageM_mono (k : ℕ) : Monotone (stageM k) := by
  intro t₁ t₂ h
  unfold stageM
  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ h) _

@[category API, AMS 42]
private lemma stageCentralWindows_bounds {k : ℕ} {w : ℕ × ℕ}
    (hw : w ∈ stageCentralWindows k) :
    stageM0 k ≤ w.1 ∧ w.1 + w.2 ≤ (stageState (k + 1)).Omega := by
  rw [mem_stageCentralWindows_iff] at hw
  rcases hw with ⟨t, ht, h, hh, rfl⟩
  have htb := trialCentralWindows_bounds (mem_trialCentralWindows_iff.mpr ⟨h, hh, rfl⟩)
  constructor
  · have hM : stageM0 k ≤ stageM k t := by unfold stageM; omega
    omega
  · have ht_le : t ≤ stageT k - 1 := by omega
    have hM_le : stageM k t ≤ stageM k (stageT k - 1) := stageM_mono k ht_le
    rw [stageState_succ_Omega]
    omega

@[category API, AMS 42]
private lemma stageCentralWindows_pairwise (k : ℕ) :
    (stageCentralWindows k).Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  unfold stageCentralWindows
  rw [List.pairwise_flatMap]
  refine ⟨fun t _ => trialCentralWindows_pairwise k t, ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro t₁ t₂ _ _ ht₁₂ a ha b hb
  have ha_ub := (trialCentralWindows_bounds ha).2
  have hb_lb := (trialCentralWindows_bounds hb).1
  have hM_step : stageM k t₁ + stageL k * stageD_step k ≤ stageM k t₂ := by
    have hsucc : stageM k t₁ + stageL k * stageD_step k ≤ stageM k (t₁ + 1) := by
      unfold stageM
      have : (t₁ + 1) * (stageL k * stageD_step k + 1) =
          t₁ * (stageL k * stageD_step k + 1) + stageL k * stageD_step k + 1 := by ring
      omega
    exact le_trans hsucc (stageM_mono k (Nat.succ_le_of_lt ht₁₂))
  omega

@[category API, AMS 42]
private lemma stageOmega_mono : Monotone (fun k => (stageState k).Omega) := by
  refine monotone_nat_of_le_succ fun k => ?_
  rw [stageState_succ_Omega]
  unfold stageM stageM0
  omega

@[category API, AMS 42]
lemma centralWindows_pairwise (K M : ℕ) :
    (centralWindows K M).Pairwise (fun a b => a.1 + a.2 ≤ b.1) := by
  unfold centralWindows
  rw [List.pairwise_flatMap]
  refine ⟨fun i _ => stageCentralWindows_pairwise (K + i), ?_⟩
  refine List.Pairwise.imp_of_mem ?_ List.pairwise_lt_range
  intro i j _ _ hij a ha b hb
  have ha_ub := (stageCentralWindows_bounds ha).2
  have hb_lb := (stageCentralWindows_bounds hb).1
  have hOm : (stageState (K + i + 1)).Omega ≤ (stageState (K + j)).Omega :=
    stageOmega_mono (by omega)
  have hM0 : (stageState (K + j)).Omega < stageM0 (K + j) := by unfold stageM0; omega
  omega

/- ### Pure-real product bound on `centralWindows K M` -/

/-- Uniform per-stage failure ratio `q = 1 / (1 + 7 / 20480000) < 1`. -/
noncomputable def stageFailureRatio : ℝ := 1 / (1 + 7 / 20480000)

@[category API, AMS 42]
lemma stageFailureRatio_mem : 0 ≤ stageFailureRatio ∧ stageFailureRatio < 1 := by
  unfold stageFailureRatio
  constructor <;> norm_num

@[category API, AMS 42]
private lemma one_sub_pow_le_inv_one_add_mul_aux {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (n : ℕ) :
    (1 - p) ^ n ≤ 1 / (1 + (n : ℝ) * p) := by
  have hdenom : 0 < 1 + (n : ℝ) * p := by positivity
  rw [le_div_iff₀ hdenom]
  have h1 : 1 + (n : ℝ) * p ≤ (1 + p) ^ n := by
    simpa [mul_comm] using one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ p) n
  have h2 : (1 - p) ^ n * (1 + (n : ℝ) * p) ≤ (1 - p) ^ n * (1 + p) ^ n :=
    mul_le_mul_of_nonneg_left h1 (pow_nonneg (by linarith) n)
  have h3 : (1 - p) ^ n * (1 + p) ^ n = (1 - p ^ 2) ^ n := by
    rw [← mul_pow]
    ring_nf
  have h4 : (1 - p ^ 2) ^ n ≤ 1 := by
    refine pow_le_one₀ ?_ ?_
    · nlinarith
    · nlinarith
  linarith

@[category API, AMS 42]
private lemma trialCentralWindows_prod_le {k t : ℕ} (ht : t < stageT k) :
    ((trialCentralWindows k t).map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod ≤
      1 - (7 / 20480000 : ℝ) / (stageT k : ℝ) := by
  set p : ℝ := (2 : ℝ)⁻¹ ^ stageD_depth k
  set nc : ℕ := stageL k - (stageEll k t - 1)
  have hprod :
      ((trialCentralWindows k t).map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod =
        (1 - p) ^ nc := by
    unfold trialCentralWindows
    rw [List.map_map]
    have hfun : ((fun w : ℕ × ℕ => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2) ∘
        (fun i => (stageU k + stageM k t + (stageEll k t - 1 + i) * stageD_step k,
          stageD_depth k))) = fun _ => 1 - p := rfl
    rw [hfun, List.map_const', List.prod_replicate, List.length_range]
  rw [hprod]
  have hp0 : 0 ≤ p := by positivity
  have hp1 : p ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  have hbern := one_sub_pow_le_inv_one_add_mul_aux hp0 hp1 nc
  have hbounds := two_pow_depth_bounds k
  have hL_pos : (0 : ℝ) < (stageL k : ℝ) := by exact_mod_cast (stageL_pos k)
  have hT_pos : (0 : ℝ) < (stageT k : ℝ) := by exact_mod_cast (stageT_pos k)
  have h2d_pos : (0 : ℝ) < (2 : ℝ) ^ stageD_depth k := by positivity
  have hp_eq : p = 1 / (2 : ℝ) ^ stageD_depth k := by
    simp [p, inv_pow, one_div]
  have hp_lo : 1 / (1280000 * (stageL k : ℝ) * (stageT k : ℝ)) ≤ p := by
    rw [hp_eq]
    have hhi : (2 : ℝ) ^ stageD_depth k ≤ 1280000 * (stageL k : ℝ) * (stageT k : ℝ) := by
      exact_mod_cast hbounds.2
    exact one_div_le_one_div_of_le h2d_pos hhi
  have hp_hi : p ≤ 1 / (640000 * (stageL k : ℝ) * (stageT k : ℝ)) := by
    rw [hp_eq]
    have hlo : 640000 * (stageL k : ℝ) * (stageT k : ℝ) ≤ (2 : ℝ) ^ stageD_depth k := by
      exact_mod_cast (le_of_lt hbounds.1)
    exact one_div_le_one_div_of_le (by positivity) hlo
  have hnc_lo : (7 / 8 : ℝ) * (stageL k : ℝ) ≤ (nc : ℝ) := by
    have h8 : 8 * stageEll k t ≤ stageL k := stageEll_le_div_eight k t ht
    have hnat : 7 * stageL k ≤ 8 * nc := by
      have : stageEll k t - 1 ≤ stageEll k t := Nat.sub_le _ _
      omega
    have hreal : (7 : ℝ) * (stageL k : ℝ) ≤ 8 * (nc : ℝ) := by exact_mod_cast hnat
    linarith
  have hnc_hi : (nc : ℝ) ≤ (stageL k : ℝ) := by
    exact_mod_cast (Nat.sub_le (stageL k) (stageEll k t - 1))
  have hncp_lo : 7 / (10240000 * (stageT k : ℝ)) ≤ (nc : ℝ) * p := by
    calc 7 / (10240000 * (stageT k : ℝ))
        = ((7 / 8 : ℝ) * (stageL k : ℝ)) * (1 / (1280000 * (stageL k : ℝ) * (stageT k : ℝ))) := by
            field_simp [hL_pos.ne', hT_pos.ne']
            ring
      _ ≤ (nc : ℝ) * p := mul_le_mul hnc_lo hp_lo (by positivity) (by positivity)
  have hncp_hi : (nc : ℝ) * p ≤ 1 := by
    have h1 : (nc : ℝ) * p ≤ (stageL k : ℝ) * (1 / (640000 * (stageL k : ℝ) * (stageT k : ℝ))) :=
      mul_le_mul hnc_hi hp_hi hp0 (le_of_lt hL_pos)
    have h2 : (stageL k : ℝ) * (1 / (640000 * (stageL k : ℝ) * (stageT k : ℝ))) =
        1 / (640000 * (stageT k : ℝ)) := by
      field_simp [hL_pos.ne', hT_pos.ne']
    have h3 : 1 / (640000 * (stageT k : ℝ)) ≤ 1 := by
      rw [div_le_one (by positivity)]
      have hT1 : (1 : ℝ) ≤ (stageT k : ℝ) := by exact_mod_cast (stageT_pos k)
      linarith
    linarith
  have hstep : 1 / (1 + (nc : ℝ) * p) ≤ 1 - (7 / 20480000 : ℝ) / (stageT k : ℝ) := by
    have hden : 0 < 1 + (nc : ℝ) * p := by positivity
    have hfrac : (7 / 20480000 : ℝ) / (stageT k : ℝ) ≤ ((nc : ℝ) * p) / (1 + (nc : ℝ) * p) := by
      calc (7 / 20480000 : ℝ) / (stageT k : ℝ)
          = (7 / (10240000 * (stageT k : ℝ))) / 2 := by ring
        _ ≤ ((nc : ℝ) * p) / 2 := div_le_div_of_nonneg_right hncp_lo (by norm_num)
        _ ≤ ((nc : ℝ) * p) / (1 + (nc : ℝ) * p) :=
            div_le_div_of_nonneg_left (by positivity) hden (by linarith)
    have hid : 1 / (1 + (nc : ℝ) * p) = 1 - ((nc : ℝ) * p) / (1 + (nc : ℝ) * p) := by
      field_simp [hden.ne']
      ring
    linarith
  exact le_trans hbern hstep

@[category API, AMS 42]
private lemma list_prod_flatMap {α : Type*} (l : List α) (g : α → List ℝ) :
    (l.flatMap g).prod = (l.map (fun x => (g x).prod)).prod := by
  induction l with
  | nil => simp
  | cons a tl ih => simp [List.flatMap_cons, List.prod_append, ih]

@[category API, AMS 42]
private lemma stageCentralWindows_prod_le (k : ℕ) :
    ((stageCentralWindows k).map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod ≤
      stageFailureRatio := by
  set f : ℕ × ℕ → ℝ := fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2
  have hf_nn : ∀ w : ℕ × ℕ, 0 ≤ f w := fun w => by
    dsimp [f]
    have : (2 : ℝ)⁻¹ ^ w.2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hflat :
      ((stageCentralWindows k).map f).prod =
        ((List.range (stageT k)).map (fun t => ((trialCentralWindows k t).map f).prod)).prod := by
    unfold stageCentralWindows
    rw [List.map_flatMap, list_prod_flatMap]
  rw [hflat]
  have hle_const :
      ((List.range (stageT k)).map (fun t => ((trialCentralWindows k t).map f).prod)).prod ≤
        ((List.range (stageT k)).map (fun _ => 1 - (7 / 20480000 : ℝ) / (stageT k : ℝ))).prod := by
    have hfin : ∀ (l : List ℕ), (∀ t ∈ l, t < stageT k) →
        (l.map (fun t => ((trialCentralWindows k t).map f).prod)).prod ≤
          (l.map (fun _ => 1 - (7 / 20480000 : ℝ) / (stageT k : ℝ))).prod := by
      intro l
      induction l with
      | nil => intro _; simp
      | cons a tl ih =>
        intro hmem
        simp only [List.map_cons, List.prod_cons]
        have ha_lt : a < stageT k := hmem a (by simp)
        have ha_le := trialCentralWindows_prod_le ha_lt
        have htl_le := ih (fun t ht => hmem t (by simp [ht]))
        have hconst_nn : 0 ≤ 1 - (7 / 20480000 : ℝ) / (stageT k : ℝ) := by
          have hT1 : (1 : ℝ) ≤ (stageT k : ℝ) := by exact_mod_cast (stageT_pos k)
          have hdiv : (7 / 20480000 : ℝ) / (stageT k : ℝ) ≤ 7 / 20480000 :=
            div_le_self (by norm_num) hT1
          linarith
        have htl_nn : 0 ≤ (tl.map (fun t => ((trialCentralWindows k t).map f).prod)).prod := by
          refine List.prod_nonneg ?_
          intro x hx
          rw [List.mem_map] at hx
          rcases hx with ⟨t, -, rfl⟩
          refine List.prod_nonneg ?_
          intro y hy
          rw [List.mem_map] at hy
          rcases hy with ⟨w, -, rfl⟩
          exact hf_nn w
        exact mul_le_mul ha_le htl_le htl_nn hconst_nn
    exact hfin (List.range (stageT k)) (fun t ht => List.mem_range.mp ht)
  rw [List.map_const', List.prod_replicate, List.length_range] at hle_const
  have hT_pos : (0 : ℝ) < (stageT k : ℝ) := by exact_mod_cast (stageT_pos k)
  have hT1 : (1 : ℝ) ≤ (stageT k : ℝ) := by exact_mod_cast (stageT_pos k)
  have hp0 : 0 ≤ (7 / 20480000 : ℝ) / (stageT k : ℝ) := by positivity
  have hp1 : (7 / 20480000 : ℝ) / (stageT k : ℝ) ≤ 1 := by
    have : (7 / 20480000 : ℝ) / (stageT k : ℝ) ≤ 7 / 20480000 :=
      div_le_self (by norm_num) hT1
    linarith
  have hbern := one_sub_pow_le_inv_one_add_mul_aux hp0 hp1 (stageT k)
  have hsimp : (stageT k : ℝ) * ((7 / 20480000 : ℝ) / (stageT k : ℝ)) = 7 / 20480000 := by
    field_simp [hT_pos.ne']
  rw [hsimp] at hbern
  exact le_trans hle_const hbern

@[category API, AMS 42]
theorem centralWindows_prod_le (K M : ℕ) :
    ((centralWindows K M).map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod ≤
      stageFailureRatio ^ M := by
  set f : ℕ × ℕ → ℝ := fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2
  have hf_nn : ∀ w : ℕ × ℕ, 0 ≤ f w := fun w => by
    dsimp [f]
    have : (2 : ℝ)⁻¹ ^ w.2 ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    linarith
  have hflat :
      ((centralWindows K M).map f).prod =
        ((List.range M).map (fun i => ((stageCentralWindows (K + i)).map f).prod)).prod := by
    unfold centralWindows
    rw [List.map_flatMap, list_prod_flatMap]
  rw [hflat]
  have hgen : ∀ (l : List ℕ),
      (l.map (fun i => ((stageCentralWindows (K + i)).map f).prod)).prod ≤
        stageFailureRatio ^ l.length := by
    intro l
    induction l with
    | nil => simp
    | cons a tl ih =>
      simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
      have ha := stageCentralWindows_prod_le (K + a)
      have htl_nn : 0 ≤ (tl.map (fun i => ((stageCentralWindows (K + i)).map f).prod)).prod := by
        refine List.prod_nonneg ?_
        intro x hx
        rw [List.mem_map] at hx
        rcases hx with ⟨i, -, rfl⟩
        refine List.prod_nonneg ?_
        intro y hy
        rw [List.mem_map] at hy
        rcases hy with ⟨w, -, rfl⟩
        exact hf_nn w
      exact mul_le_mul ha ih htl_nn stageFailureRatio_mem.1
  simpa [List.length_range] using hgen (List.range M)

/- ## 5. Scale, Separation, and Summability Bounds -/

@[category API, AMS 42]
private lemma two_mul_le_two_pow {n : ℕ} (hn : 2 ≤ n) : 2 * n ≤ 2 ^ n := by
  induction n with
  | zero => omega
  | succ m ih =>
    by_cases hm : 2 ≤ m
    · have := ih hm
      have h2m : 2 ≤ 2 ^ m := by
        have : 2 ^ 1 ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      rw [pow_succ]
      omega
    · interval_cases m <;> norm_num

@[category API, AMS 42]
lemma two_pow_stageT_le_stageL (k : ℕ) : 2 ^ stageT k ≤ stageL k := by
  unfold stageL
  have hT := stageT_ge_ten k
  have h1 : 1 ≤ 1 + stageP0 k := by omega
  have h2 : 2 ^ (stageT k - 1) ≤ 21 ^ (stageT k - 1) := Nat.pow_le_pow_left (by norm_num) _
  have hpow : 2 ^ stageT k = 2 * 2 ^ (stageT k - 1) := by
    have : stageT k = (stageT k - 1) + 1 := by omega
    conv_lhs => rw [this, pow_succ, mul_comm]
  calc 2 ^ stageT k
      = 2 * 2 ^ (stageT k - 1) := hpow
    _ ≤ 160 * 1 * 2 ^ (stageT k - 1) := by omega
    _ ≤ 160 * (1 + stageP0 k) * 21 ^ (stageT k - 1) := by
        exact Nat.mul_le_mul (Nat.mul_le_mul_left 160 h1) h2

@[category API, AMS 42]
lemma two_pow_stageT_le_stageE (k : ℕ) : 2 ^ stageT k ≤ stageE k := by
  have hL := two_pow_stageT_le_stageL k
  have hD : 1 ≤ stageD_step k := by unfold stageD_step; omega
  have hLD : stageL k ≤ stageL k * stageD_step k := Nat.le_mul_of_pos_right _ hD
  unfold stageE
  omega

@[category API, AMS 42]
lemma stageE_le_two_pow_ten_mul_stageT (k : ℕ) : stageE k ≤ 2 ^ (10 * stageT k) := by
  set T := stageT k
  have hT : 10 ≤ T := stageT_ge_ten k
  have hsum := stageT_ge_sum k
  have hP : 1 + stageP0 k ≤ T := by unfold stageP0; omega
  have hU : stageU k ≤ T := by unfold stageU; omega
  have hT_lt : T ≤ 2 ^ T := le_of_lt Nat.lt_two_pow_self
  have hL_le : stageL k ≤ 2 ^ (7 * T) := by
    unfold stageL
    have h160 : 160 ≤ 2 ^ 8 := by norm_num
    have h21 : 21 ^ (T - 1) ≤ 2 ^ (5 * (T - 1)) := by
      calc 21 ^ (T - 1) ≤ (2 ^ 5) ^ (T - 1) := Nat.pow_le_pow_left (by norm_num) _
        _ = 2 ^ (5 * (T - 1)) := by rw [← pow_mul]
    calc 160 * (1 + stageP0 k) * 21 ^ (T - 1)
        ≤ 2 ^ 8 * T * 2 ^ (5 * (T - 1)) :=
          Nat.mul_le_mul (Nat.mul_le_mul h160 hP) h21
      _ ≤ 2 ^ 8 * 2 ^ T * 2 ^ (5 * (T - 1)) :=
          Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hT_lt)
      _ = 2 ^ (8 + T + 5 * (T - 1)) := by rw [← pow_add, ← pow_add]
      _ ≤ 2 ^ (7 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h640k : 640000 ≤ 2 ^ (2 * T) := by
    calc 640000 ≤ 2 ^ 20 := by norm_num
      _ ≤ 2 ^ (2 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have harg : 640000 * stageL k * T ≤ 2 ^ (10 * T) := by
    calc 640000 * stageL k * T
        ≤ 2 ^ (2 * T) * 2 ^ (7 * T) * 2 ^ T :=
          Nat.mul_le_mul (Nat.mul_le_mul h640k hL_le) hT_lt
      _ = 2 ^ (2 * T + 7 * T + T) := by rw [← pow_add, ← pow_add]
      _ = 2 ^ (10 * T) := by ring_nf
  have hd_le : stageD_depth k ≤ 10 * T + 1 := by
    have hlog : Nat.log 2 (640000 * stageL k * T) ≤ Nat.log 2 (2 ^ (10 * T)) :=
      Nat.log_mono_right harg
    rw [Nat.log_pow (by norm_num)] at hlog
    change Nat.log 2 (640000 * stageL k * T) + 1 ≤ 10 * T + 1
    exact Nat.add_le_add_right hlog 1
  have hD_le : stageD_step k ≤ 11 * T := by
    unfold stageD_step
    omega
  have h11T_le : 11 * T ≤ 2 ^ (2 * T) := by
    calc 11 * T ≤ 2 ^ 4 * 2 ^ T := Nat.mul_le_mul (by norm_num) hT_lt
      _ = 2 ^ (4 + T) := by rw [← pow_add]
      _ ≤ 2 ^ (2 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have h12T_le : 12 * T ≤ 2 ^ (9 * T) := by
    calc 12 * T ≤ 2 ^ 4 * 2 ^ T := Nat.mul_le_mul (by norm_num) hT_lt
      _ = 2 ^ (4 + T) := by rw [← pow_add]
      _ ≤ 2 ^ (9 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hLD_le : stageL k * stageD_step k ≤ 2 ^ (9 * T) := by
    calc stageL k * stageD_step k
        ≤ 2 ^ (7 * T) * (11 * T) := Nat.mul_le_mul hL_le hD_le
      _ ≤ 2 ^ (7 * T) * 2 ^ (2 * T) := Nat.mul_le_mul_left _ h11T_le
      _ = 2 ^ (7 * T + 2 * T) := by rw [← pow_add]
      _ = 2 ^ (9 * T) := by ring_nf
  have hrest : stageU k + stageD_depth k + 2 ≤ 2 ^ (9 * T) := by
    have : stageU k + stageD_depth k + 2 ≤ 12 * T := by omega
    exact le_trans this h12T_le
  unfold stageE
  calc stageU k + stageL k * stageD_step k + stageD_depth k + 2
      = (stageU k + stageD_depth k + 2) + stageL k * stageD_step k := by omega
    _ ≤ 2 ^ (9 * T) + 2 ^ (9 * T) := Nat.add_le_add hrest hLD_le
    _ = 2 ^ (9 * T + 1) := by rw [pow_succ]; ring
    _ ≤ 2 ^ (10 * T) := Nat.pow_le_pow_right (by norm_num) (by omega)

@[category API, AMS 42]
lemma stageE_add_stageT_succ_le (k : ℕ) :
    stageE k + stageT (k + 1) + 1 ≤ stageE (k + 1) := by
  have hsum := stageT_ge_sum (k + 1)
  rw [stageState_succ_Emax] at hsum
  have hT := stageT_ge_ten (k + 1)
  have h1 : stageE k + stageT (k + 1) + 1 ≤ 2 * stageT (k + 1) := by omega
  have h2 : 2 * stageT (k + 1) ≤ 2 ^ stageT (k + 1) := two_mul_le_two_pow (by omega)
  exact le_trans (le_trans h1 h2) (two_pow_stageT_le_stageE (k + 1))

@[category API, AMS 42]
lemma stageE_strictMono : StrictMono stageE := by
  refine strictMono_nat_of_lt_succ fun k => ?_
  have h := stageE_add_stageT_succ_le k
  omega

@[category API, AMS 42]
lemma stageQ_strictMono : StrictMono stageQ := by
  intro a b hab
  unfold stageQ
  exact Nat.pow_lt_pow_right (by norm_num) (stageE_strictMono hab)

@[category API, AMS 42]
private lemma twentySeven_le_stageQ (k : ℕ) : 27 ≤ stageQ k := by
  have hT := stageT_ge_ten k
  have h1 := two_pow_stageT_le_stageE k
  have h2 : 2 ^ 10 ≤ 2 ^ stageT k := Nat.pow_le_pow_right (by norm_num) hT
  have h3 : 5 ≤ 2 ^ 10 := by decide
  have hE : 5 ≤ stageE k := le_trans h3 (le_trans h2 h1)
  have hpow : 2 ^ 5 ≤ stageQ k := Nat.pow_le_pow_right (by norm_num) hE
  exact le_trans (by decide : 27 ≤ 2 ^ 5) hpow

@[category API, AMS 42]
lemma stageQ_zero_ge_exp_exp_one : Real.exp (Real.exp 1) ≤ (stageQ 0 : ℝ) := by
  have hexp1 : Real.exp 1 ≤ 3 := le_of_lt (lt_trans Real.exp_one_lt_d9 (by norm_num))
  have h1 : Real.exp (Real.exp 1) ≤ Real.exp 3 := Real.exp_le_exp.mpr hexp1
  have h2 : Real.exp 3 ≤ 27 := by
    have h3 : Real.exp (3 : ℝ) = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h3]
    calc (Real.exp 1) ^ 3 ≤ (3 : ℝ) ^ 3 := by gcongr
      _ = 27 := by norm_num
  have hQ0 : (27 : ℝ) ≤ (stageQ 0 : ℝ) := by
    have hcast : ((27 : ℕ) : ℝ) ≤ (stageQ 0 : ℝ) := Nat.cast_le.mpr (twentySeven_le_stageQ 0)
    rwa [Nat.cast_ofNat] at hcast
  exact le_trans h1 (le_trans h2 hQ0)

@[category API, AMS 42]
lemma log_log_stageQ_le (k : ℕ) : Real.log (Real.log (stageQ k : ℝ)) ≤ 10 * (stageT k : ℝ) := by
  have hlog2_le : Real.log 2 ≤ 1 := by
    rw [Real.log_le_iff_le_exp (by norm_num)]
    have := Real.add_one_le_exp (1 : ℝ)
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hQ_cast : (stageQ k : ℝ) = (2 : ℝ) ^ stageE k := by
    unfold stageQ
    norm_cast
  have hlogQ : Real.log (stageQ k : ℝ) = (stageE k : ℝ) * Real.log 2 := by
    rw [hQ_cast, Real.log_pow]
  have hE_pos : (0 : ℝ) < (stageE k : ℝ) := by
    have h1 := two_pow_stageT_le_stageE k
    have h2 : 1 ≤ 2 ^ stageT k := Nat.one_le_two_pow
    exact_mod_cast (show 0 < stageE k by omega)
  have hlogQ_pos : 0 < Real.log (stageQ k : ℝ) := by
    rw [hlogQ]
    exact mul_pos hE_pos hlog2_pos
  have hlogQ_le : Real.log (stageQ k : ℝ) ≤ (2 : ℝ) ^ (10 * stageT k) := by
    calc Real.log (stageQ k : ℝ)
        = (stageE k : ℝ) * Real.log 2 := hlogQ
      _ ≤ (stageE k : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (le_of_lt hE_pos)
      _ = (stageE k : ℝ) := mul_one _
      _ ≤ (2 : ℝ) ^ (10 * stageT k) := by exact_mod_cast (stageE_le_two_pow_ten_mul_stageT k)
  calc Real.log (Real.log (stageQ k : ℝ))
      ≤ Real.log ((2 : ℝ) ^ (10 * stageT k)) := Real.log_le_log hlogQ_pos hlogQ_le
    _ = ((10 * stageT k : ℕ) : ℝ) * Real.log 2 := Real.log_pow 2 (10 * stageT k)
    _ ≤ ((10 * stageT k : ℕ) : ℝ) * 1 := mul_le_mul_of_nonneg_left hlog2_le (Nat.cast_nonneg _)
    _ = 10 * (stageT k : ℝ) := by push_cast; ring

@[category API, AMS 42]
lemma sum_weighted_Q_le (k : ℕ) :
    ∑ i ∈ Finset.range (k + 1), ((stageQ i : ℝ) / (stageT i : ℝ)) ≤
      2 * ((stageQ k : ℝ) / (stageT k : ℝ)) := by
  induction k with
  | zero =>
    simp only [Nat.zero_add, Finset.range_one, Finset.sum_singleton]
    have hnn : 0 ≤ (stageQ 0 : ℝ) / (stageT 0 : ℝ) := by positivity
    linarith
  | succ m ih =>
    rw [Finset.sum_range_succ]
    have hstep : 2 * ((stageQ m : ℝ) / (stageT m : ℝ)) ≤
        (stageQ (m + 1) : ℝ) / (stageT (m + 1) : ℝ) := by
      have hTm_pos : (0 : ℝ) < (stageT m : ℝ) := by exact_mod_cast (stageT_pos m)
      have hTs_pos : (0 : ℝ) < (stageT (m + 1) : ℝ) := by exact_mod_cast (stageT_pos (m + 1))
      rw [mul_div_assoc', div_le_div_iff₀ hTm_pos hTs_pos]
      have hnat : 2 * stageQ m * stageT (m + 1) ≤ stageQ (m + 1) * stageT m := by
        have hT_lt : stageT (m + 1) ≤ 2 ^ stageT (m + 1) := le_of_lt Nat.lt_two_pow_self
        have hE := stageE_add_stageT_succ_le m
        have hTm1 : 1 ≤ stageT m := stageT_pos m
        calc 2 * stageQ m * stageT (m + 1)
            ≤ 2 * 2 ^ stageE m * 2 ^ stageT (m + 1) :=
              Nat.mul_le_mul_left _ hT_lt
          _ = 2 ^ (stageE m + stageT (m + 1) + 1) := by
              rw [pow_succ, pow_add]; ring
          _ ≤ 2 ^ stageE (m + 1) := Nat.pow_le_pow_right (by norm_num) hE
          _ = stageQ (m + 1) * 1 := by unfold stageQ; ring
          _ ≤ stageQ (m + 1) * stageT m := Nat.mul_le_mul_left _ hTm1
      exact_mod_cast hnat
    linarith

@[category API, AMS 42]
private lemma four_pow_mul_stageT_le (m i : ℕ) : 4 ^ i * stageT m ≤ stageT (m + i) := by
  induction i with
  | zero => simp
  | succ j ih =>
    have hstep := four_mul_stageT_le_succ (m + j)
    have heq : m + (j + 1) = (m + j) + 1 := by omega
    rw [heq]
    calc 4 ^ (j + 1) * stageT m
        = 4 * (4 ^ j * stageT m) := by rw [pow_succ]; ring
      _ ≤ 4 * stageT (m + j) := Nat.mul_le_mul_left 4 ih
      _ ≤ stageT (m + j + 1) := hstep

@[category API, AMS 42]
private lemma inv_stageT_shift_le (m i : ℕ) :
    (1 : ℝ) / (stageT (m + i) : ℝ) ≤ ((1 : ℝ) / (stageT m : ℝ)) * ((1 : ℝ) / 4) ^ i := by
  have hTm : (0 : ℝ) < (stageT m : ℝ) := by exact_mod_cast (stageT_pos m)
  have hTmi : (0 : ℝ) < (stageT (m + i) : ℝ) := by exact_mod_cast (stageT_pos (m + i))
  have h4 : (4 : ℝ) ^ i * (stageT m : ℝ) ≤ (stageT (m + i) : ℝ) := by
    exact_mod_cast (four_pow_mul_stageT_le m i)
  have hrhs : ((1 : ℝ) / (stageT m : ℝ)) * ((1 : ℝ) / 4) ^ i =
      1 / ((4 : ℝ) ^ i * (stageT m : ℝ)) := by
    rw [one_div_pow]
    field_simp [hTm.ne']
  rw [hrhs]
  exact one_div_le_one_div_of_le (by positivity) h4

@[category API, AMS 42]
lemma summable_inv_stageT : Summable (fun k : ℕ => (1 : ℝ) / (stageT k : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 4 < 1)).mul_left
      ((1 : ℝ) / (stageT 0 : ℝ)))
  simpa using inv_stageT_shift_le 0 k

@[category API, AMS 42]
private lemma tsum_inv_stageT_shift_le (m : ℕ) :
    (∑' i : ℕ, (1 : ℝ) / (stageT (m + i) : ℝ)) ≤ (4 / 3 : ℝ) * ((1 : ℝ) / (stageT m : ℝ)) := by
  have hsum_lhs : Summable (fun i : ℕ => (1 : ℝ) / (stageT (m + i) : ℝ)) := by
    have hcomp := (summable_nat_add_iff m).mpr summable_inv_stageT
    simpa [add_comm] using hcomp
  have hsum_geom : Summable (fun i : ℕ => ((1 : ℝ) / 4) ^ i) :=
    summable_geometric_of_lt_one (by norm_num) (by norm_num)
  have hle : (∑' i : ℕ, (1 : ℝ) / (stageT (m + i) : ℝ)) ≤
      ∑' i : ℕ, ((1 : ℝ) / (stageT m : ℝ)) * ((1 : ℝ) / 4) ^ i :=
    hsum_lhs.tsum_le_tsum (inv_stageT_shift_le m) (hsum_geom.mul_left _)
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at hle
  have hval : (1 - (1 : ℝ) / 4)⁻¹ = 4 / 3 := by norm_num
  rw [hval] at hle
  linarith

@[category API, AMS 42]
lemma tsum_inv_stageT_le_one : (∑' k : ℕ, (1 : ℝ) / (stageT k : ℝ)) ≤ 1 := by
  have h0 := tsum_inv_stageT_shift_le 0
  simp only [zero_add] at h0
  have hT0 : (10 : ℝ) ≤ (stageT 0 : ℝ) := by exact_mod_cast (stageT_ge_ten 0)
  have hinv : (1 : ℝ) / (stageT 0 : ℝ) ≤ 1 / 10 :=
    one_div_le_one_div_of_le (by norm_num) hT0
  linarith

@[category API, AMS 42]
lemma tsum_tail_inv_stageT_le (k : ℕ) :
    (∑' i : ℕ, (1 : ℝ) / (stageT (k + 1 + i) : ℝ)) ≤ 2 * ((1 : ℝ) / (stageT (k + 1) : ℝ)) := by
  have h := tsum_inv_stageT_shift_le (k + 1)
  have hnn : 0 ≤ (1 : ℝ) / (stageT (k + 1) : ℝ) := by positivity
  linarith

@[category API, AMS 42]
lemma summable_inv_sqrt_stageT : Summable (fun k : ℕ => 1 / Real.sqrt (stageT k : ℝ)) := by
  refine Summable.of_nonneg_of_le (fun k => by positivity) (fun k => ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1))
  have h4 : (4 : ℝ) ^ k ≤ (stageT k : ℝ) := by
    have h := four_pow_mul_stageT_le 0 k
    have hT0 := stageT_pos 0
    have hnat : 4 ^ k ≤ stageT k := by
      calc 4 ^ k = 4 ^ k * 1 := by ring
        _ ≤ 4 ^ k * stageT 0 := Nat.mul_le_mul_left _ hT0
        _ ≤ stageT (0 + k) := h
        _ = stageT k := by simp
    exact_mod_cast hnat
  have hsqrt : (2 : ℝ) ^ k ≤ Real.sqrt (stageT k : ℝ) := by
    have hsq : ((2 : ℝ) ^ k) ^ 2 = (4 : ℝ) ^ k := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    rw [← Real.sqrt_sq (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ k), hsq]
    exact Real.sqrt_le_sqrt h4
  have hinv : 1 / Real.sqrt (stageT k : ℝ) ≤ 1 / (2 : ℝ) ^ k :=
    one_div_le_one_div_of_le (by positivity) hsqrt
  simpa [one_div_pow] using hinv

/- ## 6. Monotonicity and Uniform Asymptotic Domination -/

@[category API, AMS 42]
lemma monotoneOn_div_log_log :
    MonotoneOn (fun x : ℝ => x / Real.log (Real.log x)) (Set.Ici (Real.exp (Real.exp 1))) := by
  have hderivAt : ∀ x ∈ Set.Ici (Real.exp (Real.exp 1)),
      HasDerivAt (fun t : ℝ => t / Real.log (Real.log t))
        ((1 * Real.log (Real.log x) - x * ((Real.log x)⁻¹ * x⁻¹)) / (Real.log (Real.log x)) ^ 2)
        x := by
    intro x hx
    have hx_ge : Real.exp (Real.exp 1) ≤ x := hx
    have hexp1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge
    have hlogx_ge : Real.exp 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_ge
      rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by linarith) hlogx_ge
    have hllx_ge : 1 ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 1) hlogx_ge
      rwa [Real.log_exp] at this
    have hllx_ne : Real.log (Real.log x) ≠ 0 := by linarith
    have hd_log : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log hx_pos.ne'
    have hd_loglog : HasDerivAt (fun t => Real.log (Real.log t)) ((Real.log x)⁻¹ * x⁻¹) x :=
      (Real.hasDerivAt_log hlogx_pos.ne').comp x hd_log
    exact (hasDerivAt_id x).div hd_loglog hllx_ne
  refine monotoneOn_of_deriv_nonneg (convex_Ici _) ?_ ?_ ?_
  · intro x hx
    exact (hderivAt x hx).continuousAt.continuousWithinAt
  · intro x hx
    exact (hderivAt x (interior_subset hx)).differentiableAt.differentiableWithinAt
  · intro x hx
    have hx' : x ∈ Set.Ici (Real.exp (Real.exp 1)) := interior_subset hx
    rw [(hderivAt x hx').deriv]
    have hx_ge : Real.exp (Real.exp 1) ≤ x := hx'
    have hexp1_gt : (1 : ℝ) < Real.exp 1 := Real.one_lt_exp_iff.mpr zero_lt_one
    have hx_pos : 0 < x := lt_of_lt_of_le (Real.exp_pos _) hx_ge
    have hlogx_ge : Real.exp 1 ≤ Real.log x := by
      have := Real.log_le_log (Real.exp_pos _) hx_ge
      rwa [Real.log_exp] at this
    have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (by linarith) hlogx_ge
    have hllx_ge : 1 ≤ Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 1) hlogx_ge
      rwa [Real.log_exp] at this
    have hinv_le : (Real.log x)⁻¹ ≤ 1 := by
      rw [inv_le_one₀ hlogx_pos]
      linarith
    have hcancel : x * ((Real.log x)⁻¹ * x⁻¹) = (Real.log x)⁻¹ := by
      field_simp [hx_pos.ne']
    rw [hcancel, one_mul]
    exact div_nonneg (by linarith) (sq_nonneg _)

@[category API, AMS 42]
lemma isBigO_inv_sqrt_log_log_of_pos {C : ℝ} (hC : 0 < C) :
    (fun k : ℕ => 1 / Real.sqrt (Real.log (Real.log k))) =O[Filter.atTop]
      (fun k : ℕ => 1 / (Real.log (Real.log (Real.log k))) ^ C) := by
  have _ : 0 < C := hC
  have hll_atTop : Tendsto (fun k : ℕ => Real.log (Real.log (k : ℝ))) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlo : (fun u : ℝ => (Real.log u) ^ C) =o[atTop] (fun u : ℝ => u ^ ((1 : ℝ) / 2)) :=
    isLittleO_log_rpow_rpow_atTop C (by norm_num)
  have hbound_u : ∀ᶠ u : ℝ in atTop,
      0 < Real.log u ∧ (Real.log u) ^ C ≤ Real.sqrt u := by
    filter_upwards [hlo.bound (by norm_num : (0 : ℝ) < 1),
      eventually_gt_atTop (Real.exp 1)] with u hu hu_gt
    have hu_pos : 0 < u := lt_trans (Real.exp_pos 1) hu_gt
    have hlogu_pos : 0 < Real.log u := by
      have := Real.log_lt_log (Real.exp_pos 1) hu_gt
      rw [Real.log_exp] at this
      linarith
    refine ⟨hlogu_pos, ?_⟩
    have h1 : (Real.log u) ^ C = ‖(Real.log u) ^ C‖ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hlogu_pos) C)]
    have h2 : u ^ ((1 : ℝ) / 2) = ‖u ^ ((1 : ℝ) / 2)‖ := by
      rw [Real.norm_of_nonneg (Real.rpow_nonneg (le_of_lt hu_pos) _)]
    rw [Real.sqrt_eq_rpow]
    linarith
  rw [Asymptotics.isBigO_iff]
  refine ⟨1, ?_⟩
  filter_upwards [hll_atTop.eventually hbound_u] with k ⟨hlll_pos, hle⟩
  have hrhs_pos : 0 < (Real.log (Real.log (Real.log (k : ℝ)))) ^ C :=
    Real.rpow_pos_of_pos hlll_pos C
  have hlhs_pos : 0 < Real.sqrt (Real.log (Real.log (k : ℝ))) := lt_of_lt_of_le hrhs_pos hle
  have hinv : 1 / Real.sqrt (Real.log (Real.log (k : ℝ))) ≤
      1 / (Real.log (Real.log (Real.log (k : ℝ)))) ^ C :=
    one_div_le_one_div_of_le hrhs_pos hle
  rw [Real.norm_of_nonneg (by positivity), Real.norm_of_nonneg (by positivity), one_mul]
  exact hinv

end -- Params.lean

section -- Spikes.lean

open MeasureTheory AddCircle Filter Finset
open scoped ENNReal

/- ## 1. Single Dyadic Spike -/

/-- Height `h_d = √(2^d - 1)` of a `d`-bit dyadic spike on `[0, 2^{-d})`. -/
noncomputable def spikeH (d : ℕ) : ℝ := Real.sqrt ((2 : ℝ) ^ d - 1)

/-- Floor magnitude `g_d = 1 / √(2^d - 1)` of a `d`-bit dyadic spike on `[2^{-d}, 1)`. -/
noncomputable def spikeG (d : ℕ) : ℝ := 1 / Real.sqrt ((2 : ℝ) ^ d - 1)

/-- Real-valued `d`-bit dyadic spike on `AddCircle (1 : ℝ)`. -/
noncomputable def phiReal (d : ℕ) (x : AddCircle (1 : ℝ)) : ℝ :=
  if circleCoord x < (2 : ℝ)⁻¹ ^ d then spikeH d else -spikeG d

/-- Complex-valued `d`-bit dyadic spike on `AddCircle (1 : ℝ)`. -/
noncomputable def phiC (d : ℕ) (x : AddCircle (1 : ℝ)) : ℂ := (phiReal d x : ℂ)

@[category API, AMS 42]
private lemma two_pow_sub_one_pos {d : ℕ} (hd : 1 ≤ d) : (0 : ℝ) < (2 : ℝ) ^ d - 1 := by
  have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    simpa using this
  linarith

@[category API, AMS 42]
private lemma spikeH_pos {d : ℕ} (hd : 1 ≤ d) : 0 < spikeH d :=
  Real.sqrt_pos.mpr (two_pow_sub_one_pos hd)

@[category API, AMS 42]
private lemma spikeG_pos {d : ℕ} (hd : 1 ≤ d) : 0 < spikeG d :=
  div_pos one_pos (spikeH_pos hd)

@[category API, AMS 42]
private lemma inv_two_pow_lt_one {d : ℕ} (hd : 1 ≤ d) : (2 : ℝ)⁻¹ ^ d < 1 := by
  have h1 : (2 : ℝ)⁻¹ ^ d ≤ (2 : ℝ)⁻¹ ^ 1 :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hd
  linarith

@[category API, AMS 42]
private lemma inv_two_pow_pos (d : ℕ) : (0 : ℝ) < (2 : ℝ)⁻¹ ^ d := by
  positivity

@[category API, AMS 42]
private lemma measurable_phiReal (d : ℕ) : Measurable (phiReal d) :=
  Measurable.ite (measurableSet_Iio.preimage measurable_circleCoord)
    measurable_const measurable_const

@[category API, AMS 42]
private lemma measurable_phiC (d : ℕ) : Measurable (phiC d) :=
  Complex.continuous_ofReal.measurable.comp (measurable_phiReal d)

@[category API, AMS 42]
lemma phiReal_ge_neg_spikeG {d : ℕ} (hd : 1 ≤ d) (x : AddCircle (1 : ℝ)) :
    -spikeG d ≤ phiReal d x := by
  unfold phiReal
  split_ifs
  · linarith [spikeH_pos hd, spikeG_pos hd]
  · exact le_rfl

@[category API, AMS 42]
lemma phiReal_eq_spikeH_of_mem {d v : ℕ} {x : AddCircle (1 : ℝ)} (hx : x ∈ spikeHit v d) :
    phiReal d ((2 ^ v : ℕ) • x) = spikeH d := by
  unfold phiReal
  exact if_pos hx

@[category API, AMS 42]
lemma memLp_phiC (d : ℕ) :
    MeasureTheory.MemLp (phiC d) 2 (AddCircle.haarAddCircle (T := 1)) := by
  refine MeasureTheory.MemLp.of_bound (measurable_phiC d).aestronglyMeasurable
    (|spikeH d| + |spikeG d|) (Filter.Eventually.of_forall fun x => ?_)
  simp only [phiC, Complex.norm_real, Real.norm_eq_abs, phiReal]
  split_ifs
  · linarith [abs_nonneg (spikeG d)]
  · rw [abs_neg]
    linarith [abs_nonneg (spikeH d)]

@[category API, AMS 42]
lemma integrable_phiC (d : ℕ) :
    MeasureTheory.Integrable (phiC d) (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_phiC d).integrable one_le_two

/- ### Interval-Integral Helpers on `(0, p)` and `(p, 1)` -/

@[category API, AMS 42]
private lemma intervalIntegral_eq_of_eqOn_Ioo {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E} (h : ∀ t ∈ Set.Ioo a b, f t = g t) :
    ∫ t in a..b, f t = ∫ t in a..b, g t := by
  rw [intervalIntegral.integral_of_le hab, intervalIntegral.integral_of_le hab,
    MeasureTheory.integral_Ioc_eq_integral_Ioo, MeasureTheory.integral_Ioc_eq_integral_Ioo]
  exact MeasureTheory.setIntegral_congr_fun measurableSet_Ioo h

@[category API, AMS 42]
private lemma intervalIntegrable_of_eqOn_Ioo {E : Type*} [NormedAddCommGroup E]
    {a b : ℝ} (hab : a ≤ b) {f g : ℝ → E}
    (hg : IntervalIntegrable g MeasureTheory.volume a b)
    (h : ∀ t ∈ Set.Ioo a b, f t = g t) :
    IntervalIntegrable f MeasureTheory.volume a b := by
  refine ⟨?_, ?_⟩
  · have hg1 : IntegrableOn g (Set.Ioo a b) MeasureTheory.volume :=
      hg.1.mono_set Set.Ioo_subset_Ioc_self
    have hf1 : IntegrableOn f (Set.Ioo a b) MeasureTheory.volume :=
      hg1.congr_fun (fun t ht => (h t ht).symm) measurableSet_Ioo
    rwa [IntegrableOn, ← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
  · simp [Set.Ioc_eq_empty_of_le hab]

@[category API, AMS 42]
private lemma phiReal_coe_eq_spikeH {d : ℕ} (hd : 1 ≤ d) {t : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) ((2 : ℝ)⁻¹ ^ d)) :
    phiReal d (t : AddCircle (1 : ℝ)) = spikeH d := by
  have hp1 : (2 : ℝ)⁻¹ ^ d < 1 := inv_two_pow_lt_one hd
  have ht01 : 0 ≤ t ∧ t < 1 := ⟨ht.1.le, lt_trans ht.2 hp1⟩
  unfold phiReal
  rw [circleCoord_coe, Int.fract_eq_self.mpr ht01]
  exact if_pos ht.2

@[category API, AMS 42]
private lemma phiReal_coe_eq_neg_spikeG {d : ℕ} {t : ℝ}
    (ht : t ∈ Set.Ioo ((2 : ℝ)⁻¹ ^ d) (1 : ℝ)) :
    phiReal d (t : AddCircle (1 : ℝ)) = -spikeG d := by
  have ht01 : 0 ≤ t ∧ t < 1 := ⟨(lt_trans (inv_two_pow_pos d) ht.1).le, ht.2⟩
  unfold phiReal
  rw [circleCoord_coe, Int.fract_eq_self.mpr ht01]
  exact if_neg (not_lt.mpr ht.1.le)

@[category API, AMS 42]
lemma fourierCoeff_phiC_zero {d : ℕ} (hd : 1 ≤ d) :
    fourierCoeff (phiC d) 0 = 0 := by
  set p : ℝ := (2 : ℝ)⁻¹ ^ d
  have hp0 : 0 < p := inv_two_pow_pos d
  have hp1 : p < 1 := inv_two_pow_lt_one hd
  rw [fourierCoeff_eq_intervalIntegral (phiC d) 0 0]
  simp only [div_one, one_smul, zero_add, neg_zero, fourier_zero, one_smul]
  have hint1 : IntervalIntegrable (fun t : ℝ => phiC d (t : AddCircle (1 : ℝ)))
      MeasureTheory.volume 0 p :=
    intervalIntegrable_of_eqOn_Ioo hp0.le (g := fun _ => (spikeH d : ℂ)) intervalIntegrable_const
      fun t ht => by simp only [phiC, phiReal_coe_eq_spikeH hd ht]
  have hint2 : IntervalIntegrable (fun t : ℝ => phiC d (t : AddCircle (1 : ℝ)))
      MeasureTheory.volume p 1 :=
    intervalIntegrable_of_eqOn_Ioo hp1.le (g := fun _ => ((-spikeG d : ℝ) : ℂ))
      intervalIntegrable_const fun t ht => by
        simp only [phiC, phiReal_coe_eq_neg_spikeG ht]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ t in (0 : ℝ)..p, phiC d (t : AddCircle (1 : ℝ)) =
      ((p * spikeH d : ℝ) : ℂ) := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hp0.le (g := fun _ => (spikeH d : ℂ))
      (fun t ht => by simp only [phiC, phiReal_coe_eq_spikeH hd ht])]
    simp
  have hI2 : ∫ t in p..(1 : ℝ), phiC d (t : AddCircle (1 : ℝ)) =
      (((1 - p) * (-spikeG d) : ℝ) : ℂ) := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hp1.le (g := fun _ => ((-spikeG d : ℝ) : ℂ))
      (fun t ht => by simp only [phiC, phiReal_coe_eq_neg_spikeG ht])]
    simp
  rw [hI1, hI2, ← Complex.ofReal_add]
  have hreal : p * spikeH d + (1 - p) * (-spikeG d) = 0 := by
    have hpos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := two_pow_sub_one_pos hd
    have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ d - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
    have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
    have hp_eq : p = 1 / (2 : ℝ) ^ d := by simp [p, one_div, inv_pow]
    rw [hp_eq, spikeH, spikeG]
    field_simp [hsqrt_ne, h2d_ne]
    rw [Real.sq_sqrt hpos.le]
    ring
  rw [hreal, Complex.ofReal_zero]

@[category API, AMS 42]
private lemma fourierCoeff_phiC_ne_zero {d : ℕ} (hd : 1 ≤ d) {r : ℤ} (hr : r ≠ 0) :
    fourierCoeff (phiC d) r =
      ((spikeH d + spikeG d : ℝ) : ℂ) *
        ((Complex.exp ((-2 * Real.pi * Complex.I * (r : ℂ)) * (((2 : ℝ)⁻¹ ^ d : ℝ) : ℂ)) - 1) /
          (-2 * Real.pi * Complex.I * (r : ℂ))) := by
  set p : ℝ := (2 : ℝ)⁻¹ ^ d
  have hp0 : 0 < p := inv_two_pow_pos d
  have hp1 : p < 1 := inv_two_pow_lt_one hd
  set c : ℂ := -2 * Real.pi * Complex.I * (r : ℂ)
  have hc : c ≠ 0 := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hrC : (r : ℂ) ≠ 0 := Int.cast_ne_zero.mpr hr
    simp only [c]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hpi) Complex.I_ne_zero) hrC
  rw [fourierCoeff_eq_intervalIntegral (phiC d) r 0]
  simp only [div_one, one_smul, zero_add]
  have hfourier : ∀ t : ℝ, fourier (-r) (t : AddCircle (1 : ℝ)) = Complex.exp (c * (t : ℂ)) := by
    intro t
    rw [fourier_coe_apply]
    congr 1
    simp only [c, Int.cast_neg, Complex.ofReal_one, div_one]
    ring
  have hcont1 : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ)) * (spikeH d : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
  have hcont2 : Continuous (fun t : ℝ => Complex.exp (c * (t : ℂ)) * ((-spikeG d : ℝ) : ℂ)) :=
    (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const
  have hint1 : IntervalIntegrable (fun t : ℝ => fourier (-r) (t : AddCircle (1 : ℝ)) • phiC d (t : AddCircle (1 : ℝ)))
      MeasureTheory.volume 0 p :=
    intervalIntegrable_of_eqOn_Ioo hp0.le (hcont1.intervalIntegrable 0 p) fun t ht => by
      simp only [smul_eq_mul, hfourier, phiC, phiReal_coe_eq_spikeH hd ht]
  have hint2 : IntervalIntegrable (fun t : ℝ => fourier (-r) (t : AddCircle (1 : ℝ)) • phiC d (t : AddCircle (1 : ℝ)))
      MeasureTheory.volume p 1 :=
    intervalIntegrable_of_eqOn_Ioo hp1.le (hcont2.intervalIntegrable p 1) fun t ht => by
      simp only [smul_eq_mul, hfourier, phiC, phiReal_coe_eq_neg_spikeG ht]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ t in (0 : ℝ)..p,
      fourier (-r) (t : AddCircle (1 : ℝ)) • phiC d (t : AddCircle (1 : ℝ)) =
      ((Complex.exp (c * (p : ℂ)) - 1) / c) * (spikeH d : ℂ) := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hp0.le
      (g := fun t : ℝ => Complex.exp (c * (t : ℂ)) * (spikeH d : ℂ))
      (fun t ht => by simp only [smul_eq_mul, hfourier, phiC, phiReal_coe_eq_spikeH hd ht]),
      intervalIntegral.integral_mul_const, integral_exp_mul_complex hc]
    simp
  have hI2 : ∫ t in p..(1 : ℝ),
      fourier (-r) (t : AddCircle (1 : ℝ)) • phiC d (t : AddCircle (1 : ℝ)) =
      ((1 - Complex.exp (c * (p : ℂ))) / c) * ((-spikeG d : ℝ) : ℂ) := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hp1.le
      (g := fun t : ℝ => Complex.exp (c * (t : ℂ)) * ((-spikeG d : ℝ) : ℂ))
      (fun t ht => by simp only [smul_eq_mul, hfourier, phiC, phiReal_coe_eq_neg_spikeG ht]),
      intervalIntegral.integral_mul_const, integral_exp_mul_complex hc]
    have hexp1 : Complex.exp (c * ((1 : ℝ) : ℂ)) = 1 := by
      have harg : c * ((1 : ℝ) : ℂ) = ((-r : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
        simp only [c, Complex.ofReal_one, mul_one, Int.cast_neg]
        ring
      rw [harg]
      exact Complex.exp_int_mul_two_pi_mul_I (-r)
    rw [hexp1]
  rw [hI1, hI2]
  simp only [Complex.ofReal_add, Complex.ofReal_neg]
  ring

@[category API, AMS 42]
lemma fourierCoeff_phiC_of_dvd {d : ℕ} (hd : 1 ≤ d) {r : ℤ} (hr : ((2 ^ d : ℕ) : ℤ) ∣ r) :
    fourierCoeff (phiC d) r = 0 := by
  by_cases hr0 : r = 0
  · subst hr0
    exact fourierCoeff_phiC_zero hd
  · rw [fourierCoeff_phiC_ne_zero hd hr0]
    rcases hr with ⟨k, rfl⟩
    have harg : (-2 * Real.pi * Complex.I * ((((2 ^ d : ℕ) : ℤ) * k : ℤ) : ℂ)) *
        (((2 : ℝ)⁻¹ ^ d : ℝ) : ℂ) = ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      have h2d : ((2 : ℝ) ^ d : ℂ) ≠ 0 := by
        exact_mod_cast (pow_ne_zero d (by norm_num : (2 : ℝ) ≠ 0))
      push_cast
      rw [inv_pow]
      field_simp [h2d]
    rw [harg, Complex.exp_int_mul_two_pi_mul_I (-k), sub_self, zero_div, mul_zero]

@[category API, AMS 42]
lemma norm_sq_fourierCoeff_phiC_le {d : ℕ} (hd : 1 ≤ d) {r : ℤ} (hr : r ≠ 0) :
    ‖fourierCoeff (phiC d) r‖ ^ 2 ≤ (2 : ℝ) ^ d / (r : ℝ) ^ 2 := by
  rw [fourierCoeff_phiC_ne_zero hd hr]
  set p : ℝ := (2 : ℝ)⁻¹ ^ d
  set c : ℂ := -2 * Real.pi * Complex.I * (r : ℂ)
  have hsum_pos : 0 < spikeH d + spikeG d := add_pos (spikeH_pos hd) (spikeG_pos hd)
  have hexp_norm : ‖Complex.exp (c * (p : ℂ))‖ = 1 := by
    have harg : c * (p : ℂ) = (((-2 * Real.pi * (r : ℝ) * p : ℝ) : ℂ) * Complex.I) := by
      simp only [c]
      push_cast
      ring
    rw [harg]
    exact Complex.norm_exp_ofReal_mul_I _
  have hnum_le : ‖Complex.exp (c * (p : ℂ)) - 1‖ ≤ 2 := by
    calc
      ‖Complex.exp (c * (p : ℂ)) - 1‖ ≤ ‖Complex.exp (c * (p : ℂ))‖ + ‖(1 : ℂ)‖ :=
        norm_sub_le _ _
      _ = 1 + 1 := by rw [hexp_norm, norm_one]
      _ = 2 := by norm_num
  have hden_eq : ‖c‖ = 2 * Real.pi * |(r : ℝ)| := by
    simp only [c, norm_mul, norm_neg, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_I, mul_one, Complex.norm_intCast, abs_of_pos Real.pi_pos]
  have hr_pos : 0 < |(r : ℝ)| := abs_pos.mpr (Int.cast_ne_zero.mpr hr)
  have hnorm_le :
      ‖((spikeH d + spikeG d : ℝ) : ℂ) * ((Complex.exp (c * (p : ℂ)) - 1) / c)‖ ≤
        (spikeH d + spikeG d) / (Real.pi * |(r : ℝ)|) := by
    rw [norm_mul, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hsum_pos, hden_eq]
    have hfrac : ‖Complex.exp (c * (p : ℂ)) - 1‖ / (2 * Real.pi * |(r : ℝ)|) ≤
        2 / (2 * Real.pi * |(r : ℝ)|) :=
      div_le_div_of_nonneg_right hnum_le (by positivity)
    have hmul := mul_le_mul_of_nonneg_left hfrac hsum_pos.le
    calc
      (spikeH d + spikeG d) * (‖Complex.exp (c * (p : ℂ)) - 1‖ / (2 * Real.pi * |(r : ℝ)|))
        ≤ (spikeH d + spikeG d) * (2 / (2 * Real.pi * |(r : ℝ)|)) := hmul
      _ = (spikeH d + spikeG d) / (Real.pi * |(r : ℝ)|) := by
          field_simp [Real.pi_ne_zero, hr_pos.ne']
  have hsq1 :
      ‖((spikeH d + spikeG d : ℝ) : ℂ) * ((Complex.exp (c * (p : ℂ)) - 1) / c)‖ ^ 2 ≤
        ((spikeH d + spikeG d) / (Real.pi * |(r : ℝ)|)) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := two_pow_sub_one_pos hd
  have hsqrt_ne : Real.sqrt ((2 : ℝ) ^ d - 1) ≠ 0 := (Real.sqrt_pos.mpr hpos).ne'
  have hsum_sq : (spikeH d + spikeG d) ^ 2 = ((2 : ℝ) ^ d) ^ 2 / ((2 : ℝ) ^ d - 1) := by
    rw [spikeH, spikeG]
    have hadd : Real.sqrt ((2 : ℝ) ^ d - 1) + 1 / Real.sqrt ((2 : ℝ) ^ d - 1) =
        (2 : ℝ) ^ d / Real.sqrt ((2 : ℝ) ^ d - 1) := by
      field_simp [hsqrt_ne]
      rw [Real.sq_sqrt hpos.le]
      ring
    rw [hadd, div_pow, Real.sq_sqrt hpos.le]
  have h2d_ge : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
    have : (2 : ℝ) ^ 1 ≤ (2 : ℝ) ^ d := pow_le_pow_right₀ (by norm_num) hd
    simpa using this
  have hsum_sq_le : (spikeH d + spikeG d) ^ 2 ≤ 2 * (2 : ℝ) ^ d := by
    rw [hsum_sq, div_le_iff₀ hpos]
    nlinarith
  have hpi_sq : (2 : ℝ) ≤ Real.pi ^ 2 := by
    nlinarith [Real.two_le_pi]
  calc
    ‖((spikeH d + spikeG d : ℝ) : ℂ) * ((Complex.exp (c * (p : ℂ)) - 1) / c)‖ ^ 2
      ≤ ((spikeH d + spikeG d) / (Real.pi * |(r : ℝ)|)) ^ 2 := hsq1
    _ = (spikeH d + spikeG d) ^ 2 / (Real.pi ^ 2 * (r : ℝ) ^ 2) := by
        rw [div_pow, mul_pow, sq_abs]
    _ ≤ (2 * (2 : ℝ) ^ d) / (Real.pi ^ 2 * (r : ℝ) ^ 2) :=
        div_le_div_of_nonneg_right hsum_sq_le (by positivity)
    _ ≤ (2 * (2 : ℝ) ^ d) / (2 * (r : ℝ) ^ 2) := by
        refine div_le_div_of_nonneg_left (by positivity) (by positivity) ?_
        exact mul_le_mul_of_nonneg_right hpi_sq (sq_nonneg _)
    _ = (2 : ℝ) ^ d / (r : ℝ) ^ 2 := by
        field_simp [Int.cast_ne_zero.mpr hr]

@[category API, AMS 42]
lemma integral_norm_sq_phiC {d : ℕ} (hd : 1 ≤ d) :
    ∫ x, ‖phiC d x‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 1)) = 1 := by
  set p : ℝ := (2 : ℝ)⁻¹ ^ d
  have hp0 : 0 < p := inv_two_pow_pos d
  have hp1 : p < 1 := inv_two_pow_lt_one hd
  rw [haarAddCircle_one_eq_volume, ← AddCircle.intervalIntegral_preimage (1 : ℝ) 0]
  simp only [zero_add]
  have hint1 : IntervalIntegrable (fun t : ℝ => ‖phiC d (t : AddCircle (1 : ℝ))‖ ^ 2)
      MeasureTheory.volume 0 p :=
    intervalIntegrable_of_eqOn_Ioo hp0.le (g := fun _ => spikeH d ^ 2) intervalIntegrable_const
      fun t ht => by
        simp only [phiC, phiReal_coe_eq_spikeH hd ht, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hint2 : IntervalIntegrable (fun t : ℝ => ‖phiC d (t : AddCircle (1 : ℝ))‖ ^ 2)
      MeasureTheory.volume p 1 :=
    intervalIntegrable_of_eqOn_Ioo hp1.le (g := fun _ => spikeG d ^ 2) intervalIntegrable_const
      fun t ht => by
        simp only [phiC, phiReal_coe_eq_neg_spikeG ht, Complex.norm_real, Real.norm_eq_abs, abs_neg,
          sq_abs]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
  have hI1 : ∫ t in (0 : ℝ)..p, ‖phiC d (t : AddCircle (1 : ℝ))‖ ^ 2 = p * spikeH d ^ 2 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hp0.le (g := fun _ => spikeH d ^ 2)
      (fun t ht => by
        simp only [phiC, phiReal_coe_eq_spikeH hd ht, Complex.norm_real, Real.norm_eq_abs, sq_abs])]
    simp [smul_eq_mul]
  have hI2 : ∫ t in p..(1 : ℝ), ‖phiC d (t : AddCircle (1 : ℝ))‖ ^ 2 = (1 - p) * spikeG d ^ 2 := by
    rw [intervalIntegral_eq_of_eqOn_Ioo hp1.le (g := fun _ => spikeG d ^ 2)
      (fun t ht => by
        simp only [phiC, phiReal_coe_eq_neg_spikeG ht, Complex.norm_real, Real.norm_eq_abs,
          abs_neg, sq_abs])]
    simp [smul_eq_mul]
  rw [hI1, hI2]
  have hpos : (0 : ℝ) < (2 : ℝ) ^ d - 1 := two_pow_sub_one_pos hd
  have h2d_ne : (2 : ℝ) ^ d ≠ 0 := by positivity
  have hp_eq : p = 1 / (2 : ℝ) ^ d := by simp [p, one_div, inv_pow]
  rw [hp_eq, spikeH, spikeG, Real.sq_sqrt hpos.le, div_pow, one_pow, Real.sq_sqrt hpos.le]
  field_simp [hpos.ne', h2d_ne]
  ring

/- ## 2. Parseval Helper, Dilated Spike Support, and Tail Bound -/

@[category API, AMS 42]
private lemma fourierCoeff_toLp_eq {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MeasureTheory.MemLp g 2 (AddCircle.haarAddCircle (T := 1))) (r : ℤ) :
    fourierCoeff (hg.toLp g) r = fourierCoeff g r := by
  unfold fourierCoeff
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]

@[category API, AMS 42]
private lemma norm_sq_toLp_eq_integral {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MeasureTheory.MemLp g 2 (AddCircle.haarAddCircle (T := 1))) :
    ‖hg.toLp g‖ ^ 2 = ∫ x, ‖g x‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 1)) := by
  have hinner : RCLike.re (inner ℂ (hg.toLp g) (hg.toLp g)) = ‖hg.toLp g‖ ^ 2 :=
    inner_self_eq_norm_sq (hg.toLp g)
  rw [← hinner, MeasureTheory.L2.inner_def]
  have hint : MeasureTheory.Integrable
      (fun x => inner ℂ ((hg.toLp g) x) ((hg.toLp g) x))
      (AddCircle.haarAddCircle (T := 1)) :=
    MeasureTheory.L2.integrable_inner (hg.toLp g) (hg.toLp g)
  rw [show RCLike.re (∫ x, inner ℂ ((hg.toLp g) x) ((hg.toLp g) x)
      ∂(AddCircle.haarAddCircle (T := 1))) =
      ∫ x, RCLike.re (inner ℂ ((hg.toLp g) x) ((hg.toLp g) x))
        ∂(AddCircle.haarAddCircle (T := 1)) from (integral_re hint).symm]
  refine MeasureTheory.integral_congr_ae ?_
  filter_upwards [hg.coeFn_toLp] with x hx
  rw [hx]
  exact inner_self_eq_norm_sq (g x)

@[category API, AMS 42]
private lemma hasSum_norm_sq_fourierCoeff {g : AddCircle (1 : ℝ) → ℂ}
    (hg : MeasureTheory.MemLp g 2 (AddCircle.haarAddCircle (T := 1))) :
    HasSum (fun r : ℤ => ‖fourierCoeff g r‖ ^ 2)
      (∫ x, ‖g x‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 1))) := by
  have h1 : HasSum (fun i : ℤ => ‖fourierBasis.repr (hg.toLp g) i‖ ^ 2)
      (‖fourierBasis.repr (hg.toLp g)‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm (by simp) (fourierBasis.repr (hg.toLp g))
  rw [fourierBasis.repr.norm_map, norm_sq_toLp_eq_integral hg] at h1
  refine h1.congr_fun fun i => ?_
  rw [fourierBasis_repr, fourierCoeff_toLp_eq hg i]

@[category API, AMS 42]
private lemma memLp_dilatedSpike (d v : ℕ) :
    MeasureTheory.MemLp (fun x : AddCircle (1 : ℝ) => phiC d ((2 ^ v : ℕ) • x)) 2
      (AddCircle.haarAddCircle (T := 1)) :=
  memLp_comp_nsmul_haarAddCircle (pow_pos (by decide) v) (memLp_phiC d)

@[category API, AMS 42]
private lemma integral_norm_sq_dilatedSpike {d v : ℕ} (hd : 1 ≤ d) :
    ∫ x, ‖phiC d ((2 ^ v : ℕ) • x)‖ ^ 2 ∂(AddCircle.haarAddCircle (T := 1)) = 1 := by
  have hnorm_int : MeasureTheory.Integrable (fun x : AddCircle (1 : ℝ) => ‖phiC d x‖ ^ 2)
      (AddCircle.haarAddCircle (T := 1)) := (memLp_phiC d).norm.integrable_sq
  rw [integral_comp_nsmul_haarAddCircle (pow_pos (by decide) v) hnorm_int,
    integral_norm_sq_phiC hd]

@[category API, AMS 42]
private lemma hasSum_norm_sq_fourierCoeff_dilatedSpike {d v : ℕ} (hd : 1 ≤ d) :
    HasSum (fun r : ℤ => ‖fourierCoeff (fun x => phiC d ((2 ^ v : ℕ) • x)) r‖ ^ 2) 1 := by
  simpa [integral_norm_sq_dilatedSpike hd] using
    hasSum_norm_sq_fourierCoeff (memLp_dilatedSpike d v)

@[category API, AMS 42]
lemma fourierCoeff_dilatedSpike_support {d v : ℕ} (hd : 1 ≤ d) {r : ℤ}
    (h : fourierCoeff (fun x => phiC d ((2 ^ v : ℕ) • x)) r ≠ 0) :
    r ≠ 0 ∧ ((2 ^ v : ℕ) : ℤ) ∣ r ∧ ¬ (((2 ^ (v + d) : ℕ) : ℤ) ∣ r) := by
  have hm : 0 < 2 ^ v := pow_pos (by decide) v
  have hint : MeasureTheory.Integrable (phiC d) (AddCircle.haarAddCircle (T := 1)) :=
    integrable_phiC d
  have hdvd : ((2 ^ v : ℕ) : ℤ) ∣ r := by
    by_contra hndvd
    exact h (fourierCoeff_comp_nsmul_of_not_dvd hm hint hndvd)
  rcases hdvd with ⟨q, rfl⟩
  have hfc : fourierCoeff (fun x => phiC d ((2 ^ v : ℕ) • x)) (((2 ^ v : ℕ) : ℤ) * q) =
      fourierCoeff (phiC d) q := fourierCoeff_comp_nsmul_mul hm hint q
  rw [hfc] at h
  have hq0 : q ≠ 0 := by
    intro h0
    subst h0
    exact h (fourierCoeff_phiC_zero hd)
  have hr0 : ((2 ^ v : ℕ) : ℤ) * q ≠ 0 :=
    mul_ne_zero (Int.natCast_ne_zero.mpr hm.ne') hq0
  have hndvd_vd : ¬ (((2 ^ (v + d) : ℕ) : ℤ) ∣ ((2 ^ v : ℕ) : ℤ) * q) := by
    intro hvd
    rcases hvd with ⟨k, hk⟩
    have hpow : ((2 ^ (v + d) : ℕ) : ℤ) = ((2 ^ v : ℕ) : ℤ) * ((2 ^ d : ℕ) : ℤ) := by
      rw [pow_add, Nat.cast_mul]
    rw [hpow, mul_assoc] at hk
    have hqdvd : ((2 ^ d : ℕ) : ℤ) ∣ q :=
      ⟨k, mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') hk⟩
    exact h (fourierCoeff_phiC_of_dvd hd hqdvd)
  exact ⟨hr0, ⟨q, rfl⟩, hndvd_vd⟩

@[category API, AMS 42]
private lemma summable_inv_sq_shift (Q₀ : ℕ) :
    Summable (fun n : ℕ => (1 : ℝ) / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2) := by
  have h0 : Summable (fun k : ℕ => (1 : ℝ) / (k : ℝ) ^ 2) := by
    simp only [one_div]
    exact Real.summable_nat_pow_inv.mpr (by norm_num)
  exact (summable_nat_add_iff (Q₀ + 1)).mpr h0 |>.congr fun n => by
    congr 2; push_cast; ring

@[category API, AMS 42]
private lemma tsum_inv_sq_shift_le {Q₀ : ℕ} (hQ : 1 ≤ Q₀) :
    (∑' n : ℕ, (1 : ℝ) / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2) ≤ 1 / (Q₀ : ℝ) := by
  refine Real.tsum_le_of_sum_range_le (fun n => by positivity) fun M => ?_
  have hterm : ∀ n : ℕ,
      (1 : ℝ) / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2 ≤
        1 / ((Q₀ + n : ℕ) : ℝ) - 1 / ((Q₀ + n + 1 : ℕ) : ℝ) := by
    intro n
    have h1 : (0 : ℝ) < ((Q₀ + n : ℕ) : ℝ) := by positivity
    have h2 : (0 : ℝ) < ((Q₀ + n + 1 : ℕ) : ℝ) := by positivity
    have hsub : 1 / ((Q₀ + n : ℕ) : ℝ) - 1 / ((Q₀ + n + 1 : ℕ) : ℝ) =
        1 / (((Q₀ + n : ℕ) : ℝ) * ((Q₀ + n + 1 : ℕ) : ℝ)) := by
      field_simp [h1.ne', h2.ne']
      push_cast
      ring
    rw [hsub]
    have hle : ((Q₀ + n : ℕ) : ℝ) * ((Q₀ + n + 1 : ℕ) : ℝ) ≤
        ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2 := by
      push_cast
      nlinarith
    exact one_div_le_one_div_of_le (by positivity) hle
  calc
    ∑ n ∈ Finset.range M, (1 : ℝ) / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2
      ≤ ∑ n ∈ Finset.range M, (1 / ((Q₀ + n : ℕ) : ℝ) - 1 / ((Q₀ + n + 1 : ℕ) : ℝ)) :=
        Finset.sum_le_sum fun n _ => hterm n
    _ = 1 / ((Q₀ + 0 : ℕ) : ℝ) - 1 / ((Q₀ + M : ℕ) : ℝ) := by
        simpa [Nat.add_assoc] using
          Finset.sum_range_sub' (fun n : ℕ => (1 : ℝ) / ((Q₀ + n : ℕ) : ℝ)) M
    _ ≤ 1 / (Q₀ : ℝ) := by
        have hnn : (0 : ℝ) ≤ 1 / ((Q₀ + M : ℕ) : ℝ) := by positivity
        simp only [Nat.add_zero]
        linarith

@[category API, AMS 42]
theorem tsum_tail_dilatedSpike {d v N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) :
    ∑' (r : {r : ℤ // (N : ℤ) < |r|}),
      ‖fourierCoeff (fun x => phiC d ((2 ^ v : ℕ) • x)) r.1‖ ^ 2 ≤
      4 * min 1 ((2 : ℝ) ^ (d + v) / (N : ℝ)) := by
  set g : AddCircle (1 : ℝ) → ℂ := fun x => phiC d ((2 ^ v : ℕ) • x)
  have hsum_all : HasSum (fun r : ℤ => ‖fourierCoeff g r‖ ^ 2) 1 :=
    hasSum_norm_sq_fourierCoeff_dilatedSpike hd
  have hle_one :
      ∑' (r : {r : ℤ // (N : ℤ) < |r|}), ‖fourierCoeff g r.1‖ ^ 2 ≤ 1 := by
    change ∑' (r : ({r : ℤ | (N : ℤ) < |r|} : Set ℤ)), ‖fourierCoeff g r.1‖ ^ 2 ≤ 1
    rw [tsum_subtype {r : ℤ | (N : ℤ) < |r|} (fun r : ℤ => ‖fourierCoeff g r‖ ^ 2)]
    calc
      ∑' r : ℤ, Set.indicator {r : ℤ | (N : ℤ) < |r|} (fun r : ℤ => ‖fourierCoeff g r‖ ^ 2) r
        ≤ ∑' r : ℤ, ‖fourierCoeff g r‖ ^ 2 := by
            refine (hsum_all.summable.indicator _).tsum_le_tsum (fun r => ?_) hsum_all.summable
            by_cases hr : (N : ℤ) < |r|
            · simp [Set.indicator, hr]
            · simp [Set.indicator, hr]
      _ = 1 := hsum_all.tsum_eq
  rw [mul_min_of_nonneg _ _ (by norm_num : (0 : ℝ) ≤ 4), le_min_iff]
  refine ⟨by linarith, ?_⟩
  by_cases hNv : N < 2 ^ v
  · have hge1 : (1 : ℝ) ≤ (2 : ℝ) ^ (d + v) / (N : ℝ) := by
      rw [le_div_iff₀ (by positivity : (0 : ℝ) < (N : ℝ)), one_mul]
      have h1 : (N : ℝ) ≤ (2 : ℝ) ^ v := by exact_mod_cast hNv.le
      have h2 : (2 : ℝ) ^ v ≤ (2 : ℝ) ^ (d + v) :=
        pow_le_pow_right₀ (by norm_num) (Nat.le_add_left v d)
      linarith
    linarith
  · push Not at hNv
    set m : ℕ := 2 ^ v
    have hm : 0 < m := pow_pos (by decide) v
    set Q₀ : ℕ := N / m
    have hQ₀ : 1 ≤ Q₀ := Nat.div_pos hNv hm
    have hQ₀_mul_le : m * Q₀ ≤ N := Nat.mul_div_le N m
    have hN_lt : N < m * (Q₀ + 1) := by
      have h1 : N < m * (N / m) + m := by
        have := Nat.div_add_mod N m
        have := Nat.mod_lt N hm
        omega
      simpa [Q₀, mul_add, mul_one] using h1
    let ι : ℕ ⊕ ℕ → ℤ := Sum.elim
      (fun n => (m : ℤ) * ((Q₀ + 1 + n : ℕ) : ℤ))
      (fun n => -((m : ℤ) * ((Q₀ + 1 + n : ℕ) : ℤ)))
    have hι_inj : Function.Injective ι := by
      intro x y hxy
      cases x with
      | inl n₁ =>
        cases y with
        | inl n₂ =>
          simp only [ι, Sum.elim_inl] at hxy
          have hq := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') hxy
          have hnat : Q₀ + 1 + n₁ = Q₀ + 1 + n₂ := Int.ofNat.inj hq
          congr 1; omega
        | inr n₂ =>
          simp only [ι, Sum.elim_inl, Sum.elim_inr] at hxy
          have hpos1 : (0 : ℤ) < (m : ℤ) * ((Q₀ + 1 + n₁ : ℕ) : ℤ) := by positivity
          have hpos2 : (0 : ℤ) < (m : ℤ) * ((Q₀ + 1 + n₂ : ℕ) : ℤ) := by positivity
          linarith
      | inr n₁ =>
        cases y with
        | inl n₂ =>
          simp only [ι, Sum.elim_inl, Sum.elim_inr] at hxy
          have hpos1 : (0 : ℤ) < (m : ℤ) * ((Q₀ + 1 + n₁ : ℕ) : ℤ) := by positivity
          have hpos2 : (0 : ℤ) < (m : ℤ) * ((Q₀ + 1 + n₂ : ℕ) : ℤ) := by positivity
          linarith
        | inr n₂ =>
          simp only [ι, Sum.elim_inr, neg_inj] at hxy
          have hq := mul_left_cancel₀ (Int.natCast_ne_zero.mpr hm.ne') hxy
          have hnat : Q₀ + 1 + n₁ = Q₀ + 1 + n₂ := Int.ofNat.inj hq
          congr 1; omega
    let F : ℤ → ℝ := Set.indicator {r : ℤ | (N : ℤ) < |r|} (fun r : ℤ => ‖fourierCoeff g r‖ ^ 2)
    have hι_supp : ∀ r : ℤ, r ∉ Set.range ι → F r = 0 := by
      intro r hr_not
      by_contra hFr
      have hmem : (N : ℤ) < |r| := by
        by_contra hnot
        exact hFr (by simp [F, hnot])
      have hfc_ne : fourierCoeff g r ≠ 0 := by
        intro h0
        exact hFr (by simp [F, hmem, h0])
      obtain ⟨hr0, hdvd, _⟩ := fourierCoeff_dilatedSpike_support hd hfc_ne
      rcases hdvd with ⟨q, rfl⟩
      have habs : (N : ℤ) < (m : ℤ) * (q.natAbs : ℤ) := by
        rw [abs_mul, abs_of_pos (Int.natCast_pos.mpr hm), Int.abs_eq_natAbs] at hmem
        exact hmem
      have hQ_lt : Q₀ < q.natAbs := by
        have h1 : (m : ℤ) * (Q₀ : ℤ) < (m : ℤ) * (q.natAbs : ℤ) := by
          have hle : (m : ℤ) * (Q₀ : ℤ) ≤ (N : ℤ) := by exact_mod_cast hQ₀_mul_le
          linarith
        have h2 : (Q₀ : ℤ) < (q.natAbs : ℤ) :=
          lt_of_mul_lt_mul_left h1 (Int.natCast_nonneg m)
        exact_mod_cast h2
      have hq_ge : Q₀ + 1 ≤ q.natAbs := hQ_lt
      set n : ℕ := q.natAbs - (Q₀ + 1)
      have hn : Q₀ + 1 + n = q.natAbs := Nat.add_sub_of_le hq_ge
      apply hr_not
      rcases le_or_gt 0 q with hqpos | hqneg
      · refine ⟨Sum.inl n, ?_⟩
        simp only [ι, Sum.elim_inl, hn, Int.natAbs_of_nonneg hqpos]
        rfl
      · refine ⟨Sum.inr n, ?_⟩
        simp only [ι, Sum.elim_inr, hn]
        have hqneg' : ((q.natAbs : ℕ) : ℤ) = -q := by
          have := Int.abs_eq_natAbs q
          rw [abs_of_neg hqneg] at this
          exact this.symm
        rw [hqneg']
        ring
    have heq_sum :
        ∑' (r : {r : ℤ // (N : ℤ) < |r|}), ‖fourierCoeff g r.1‖ ^ 2 = ∑' x : ℕ ⊕ ℕ, F (ι x) := by
      change ∑' (r : ({r : ℤ | (N : ℤ) < |r|} : Set ℤ)), ‖fourierCoeff g r.1‖ ^ 2 = _
      rw [tsum_subtype {r : ℤ | (N : ℤ) < |r|} (fun r : ℤ => ‖fourierCoeff g r‖ ^ 2)]
      have hsupp : Function.support F ⊆ Set.range ι := fun r hr =>
        by_contra fun hnot => hr (hι_supp r hnot)
      exact (Function.Injective.tsum_eq hι_inj hsupp).symm
    let B : ℕ ⊕ ℕ → ℝ := Sum.elim
      (fun n => (2 : ℝ) ^ d / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2)
      (fun n => (2 : ℝ) ^ d / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2)
    have hB_half : Summable (fun n : ℕ => (2 : ℝ) ^ d / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2) := by
      have := (summable_inv_sq_shift Q₀).mul_left ((2 : ℝ) ^ d)
      exact this.congr fun n => by ring
    have hB_inl : Summable (Set.indicator (Set.range Sum.inl) B) :=
      (Sum.inl_injective.summable_iff (by intro x hx; simp [Set.indicator, hx])).mp
        (hB_half.congr fun n => by simp [B])
    have hB_inr : Summable (Set.indicator (Set.range Sum.inr) B) :=
      (Sum.inr_injective.summable_iff (by intro x hx; simp [Set.indicator, hx])).mp
        (hB_half.congr fun n => by simp [B])
    have hB_summable : Summable B := (hB_inl.add hB_inr).congr fun x => by
      cases x <;> simp [Set.indicator]
    have hF_le_B : ∀ x : ℕ ⊕ ℕ, F (ι x) ≤ B x := by
      intro x
      have hterm : ‖fourierCoeff g (ι x)‖ ^ 2 ≤ B x := by
        cases x with
        | inl n =>
          simp only [ι, B, Sum.elim_inl]
          rw [fourierCoeff_comp_nsmul_mul hm (integrable_phiC d)]
          have hne : ((Q₀ + 1 + n : ℕ) : ℤ) ≠ 0 := by positivity
          simpa using norm_sq_fourierCoeff_phiC_le hd hne
        | inr n =>
          simp only [ι, B, Sum.elim_inr]
          have hmul : -((m : ℤ) * ((Q₀ + 1 + n : ℕ) : ℤ)) =
              (m : ℤ) * (-((Q₀ + 1 + n : ℕ) : ℤ)) := by ring
          rw [hmul, fourierCoeff_comp_nsmul_mul hm (integrable_phiC d)]
          have hne : -((Q₀ + 1 + n : ℕ) : ℤ) ≠ 0 := by
            have : (0 : ℤ) < ((Q₀ + 1 + n : ℕ) : ℤ) := by positivity
            omega
          have hbound := norm_sq_fourierCoeff_phiC_le hd hne
          calc
            ‖fourierCoeff (phiC d) (-((Q₀ + 1 + n : ℕ) : ℤ))‖ ^ 2
              ≤ (2 : ℝ) ^ d / ((-((Q₀ + 1 + n : ℕ) : ℤ) : ℤ) : ℝ) ^ 2 := hbound
            _ = (2 : ℝ) ^ d / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2 := by
                push_cast; ring
      by_cases hmem : (N : ℤ) < |ι x|
      · simpa [F, hmem] using hterm
      · have hB_nn : 0 ≤ B x := by cases x <;> simp only [B, Sum.elim_inl, Sum.elim_inr] <;> positivity
        simpa [F, hmem] using hB_nn
    have hF_summable : Summable (fun x : ℕ ⊕ ℕ => F (ι x)) := by
      refine Summable.of_nonneg_of_le (fun x => ?_) hF_le_B hB_summable
      by_cases hmem : (N : ℤ) < |ι x| <;> simp [F, hmem]
    have hsum_B : ∑' x : ℕ ⊕ ℕ, B x =
        2 * (2 : ℝ) ^ d * ∑' n : ℕ, (1 : ℝ) / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2 := by
      rw [Summable.tsum_sum (f := B) hB_half hB_half]
      simp only [B, Sum.elim_inl, Sum.elim_inr]
      have hfactor : ∑' n : ℕ, (2 : ℝ) ^ d / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2 =
          (2 : ℝ) ^ d * ∑' n : ℕ, (1 : ℝ) / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2 := by
        rw [← tsum_mul_left]
        congr 1; ext n; ring
      rw [hfactor]
      ring
    have hQ₀_inv_le : (1 : ℝ) / (Q₀ : ℝ) ≤ 2 * (2 : ℝ) ^ v / (N : ℝ) := by
      rw [div_le_div_iff₀ (by positivity : (0 : ℝ) < (Q₀ : ℝ))
        (by positivity : (0 : ℝ) < (N : ℝ))]
      have hN_le : (N : ℝ) ≤ (2 : ℝ) ^ v * ((Q₀ : ℝ) + 1) := by
        have : N ≤ 2 ^ v * (Q₀ + 1) := hN_lt.le
        exact_mod_cast this
      have h1_le_Q₀ : (1 : ℝ) ≤ (Q₀ : ℝ) := by exact_mod_cast hQ₀
      nlinarith [pow_pos (by norm_num : (0 : ℝ) < 2) v]
    calc
      ∑' (r : {r : ℤ // (N : ℤ) < |r|}), ‖fourierCoeff g r.1‖ ^ 2
        = ∑' x : ℕ ⊕ ℕ, F (ι x) := heq_sum
      _ ≤ ∑' x : ℕ ⊕ ℕ, B x := hF_summable.tsum_le_tsum hF_le_B hB_summable
      _ = 2 * (2 : ℝ) ^ d * ∑' n : ℕ, (1 : ℝ) / ((Q₀ + 1 + n : ℕ) : ℝ) ^ 2 := hsum_B
      _ ≤ 2 * (2 : ℝ) ^ d * (1 / (Q₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (tsum_inv_sq_shift_le hQ₀) (by positivity)
      _ ≤ 2 * (2 : ℝ) ^ d * (2 * (2 : ℝ) ^ v / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left hQ₀_inv_le (by positivity)
      _ = 4 * ((2 : ℝ) ^ (d + v) / (N : ℝ)) := by
          rw [pow_add]
          ring

/- ## 3. Spike Blocks (`BlockParams`, `blockReal`, `blockFun`, `blockLp`) -/

/-- Parameters of a single spike block (with constant `B = 100`, `λ = 1 / T`). -/
structure BlockParams where
  T : ℕ
  L : ℕ
  d : ℕ
  D : ℕ
  U : ℕ
  hT : 1 ≤ T
  hL : 1 ≤ L
  hd : 1 ≤ d
  hD : d + 2 ≤ D
  h2d_lo : 640000 * L * T ≤ 2 ^ d

noncomputable def BlockParams.lam (p : BlockParams) : ℝ := 1 / (p.T : ℝ)
def BlockParams.E (p : BlockParams) : ℕ := p.U + p.L * p.D + p.d + 2
def BlockParams.Q (p : BlockParams) : ℕ := 2 ^ p.E

noncomputable def blockReal (p : BlockParams) (x : AddCircle (1 : ℝ)) : ℝ :=
  Real.sqrt (p.lam / (p.L : ℝ)) *
    ∑ q ∈ Finset.range p.L, phiReal p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)

noncomputable def blockFun (p : BlockParams) (x : AddCircle (1 : ℝ)) : ℂ :=
  (blockReal p x : ℂ)

@[category API, AMS 42]
private lemma blockFun_eq_sum (p : BlockParams) :
    blockFun p = fun x =>
      ((Real.sqrt (p.lam / (p.L : ℝ)) : ℝ) : ℂ) *
        ∑ q ∈ Finset.range p.L, phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x) := by
  ext x
  simp [blockFun, blockReal, phiC]

@[category API, AMS 42]
lemma memLp_blockFun (p : BlockParams) :
    MeasureTheory.MemLp (blockFun p) 2 (AddCircle.haarAddCircle (T := 1)) := by
  rw [blockFun_eq_sum]
  have hsum : MeasureTheory.MemLp
      (fun x : AddCircle (1 : ℝ) =>
        ∑ q ∈ Finset.range p.L, phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x))
      2 (AddCircle.haarAddCircle (T := 1)) := by
    have h := MeasureTheory.memLp_finsetSum (Finset.range p.L)
      (fun q _ => memLp_dilatedSpike p.d (p.U + q * p.D))
    simpa [Finset.sum_apply] using h
  exact hsum.const_mul ((Real.sqrt (p.lam / (p.L : ℝ)) : ℝ) : ℂ)

noncomputable def blockLp (p : BlockParams) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := 1)) :=
  (memLp_blockFun p).toLp (blockFun p)

@[category API, AMS 42]
lemma fourierCoeff_blockLp (p : BlockParams) (r : ℤ) :
    fourierCoeff (blockLp p) r = fourierCoeff (blockFun p) r :=
  fourierCoeff_toLp_eq (memLp_blockFun p) r

@[category API, AMS 42]
private lemma fourierCoeff_blockFun_eq (p : BlockParams) (r : ℤ) :
    fourierCoeff (blockFun p) r =
      ((Real.sqrt (p.lam / (p.L : ℝ)) : ℝ) : ℂ) *
        ∑ q ∈ Finset.range p.L,
          fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r := by
  unfold fourierCoeff
  have hfun : (fun x : AddCircle (1 : ℝ) => fourier (-r) x • blockFun p x) =
      (fun x : AddCircle (1 : ℝ) =>
        ((Real.sqrt (p.lam / (p.L : ℝ)) : ℝ) : ℂ) *
          ∑ q ∈ Finset.range p.L,
            fourier (-r) x • phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) := by
    ext x
    rw [blockFun_eq_sum]
    simp only [smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun q _ => ?_
    ring
  rw [hfun, MeasureTheory.integral_const_mul, MeasureTheory.integral_finsetSum]
  intro q _
  exact ((memLp_dilatedSpike p.d (p.U + q * p.D)).integrable one_le_two).fourier_smul (-r)

@[category API, AMS 42]
lemma fourierCoeff_blockFun_zero (p : BlockParams) :
    fourierCoeff (blockFun p) 0 = 0 := by
  rw [fourierCoeff_blockFun_eq]
  have hzero : ∀ q ∈ Finset.range p.L,
      fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) 0 = 0 := by
    intro q _
    have h0 : (0 : ℤ) = ((2 ^ (p.U + q * p.D) : ℕ) : ℤ) * 0 := by ring
    rw [h0, fourierCoeff_comp_nsmul_mul (pow_pos (by decide) _) (integrable_phiC p.d) 0]
    exact fourierCoeff_phiC_zero p.hd
  rw [Finset.sum_eq_zero hzero, mul_zero]

@[category API, AMS 42]
private lemma fourierCoeff_block_spike_disjoint (p : BlockParams) {q₁ q₂ : ℕ} (hne : q₁ ≠ q₂)
    {r : ℤ}
    (h1 : fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q₁ * p.D) : ℕ) • x)) r ≠ 0)
    (h2 : fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q₂ * p.D) : ℕ) • x)) r ≠ 0) :
    False := by
  have aux : ∀ a b : ℕ, a < b →
      fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + a * p.D) : ℕ) • x)) r ≠ 0 →
      fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + b * p.D) : ℕ) • x)) r ≠ 0 → False := by
    intro a b hab ha hb
    obtain ⟨_, _, hndvd_a⟩ := fourierCoeff_dilatedSpike_support p.hd ha
    obtain ⟨_, hdvd_b, _⟩ := fourierCoeff_dilatedSpike_support p.hd hb
    have hexp : p.U + a * p.D + p.d ≤ p.U + b * p.D := by
      have h1 : a + 1 ≤ b := hab
      have h2 : (a + 1) * p.D ≤ b * p.D := Nat.mul_le_mul_right p.D h1
      have h3 : a * p.D + p.d ≤ (a + 1) * p.D := by
        rw [Nat.add_mul, one_mul]
        have := p.hD
        omega
      omega
    have hpow_dvd : ((2 ^ (p.U + a * p.D + p.d) : ℕ) : ℤ) ∣ ((2 ^ (p.U + b * p.D) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hexp
    exact hndvd_a (dvd_trans hpow_dvd hdvd_b)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux q₁ q₂ hlt h1 h2
  · exact aux q₂ q₁ hgt h2 h1

@[category API, AMS 42]
lemma fourierCoeff_blockFun_support (p : BlockParams) {r : ℤ}
    (h : fourierCoeff (blockFun p) r ≠ 0) :
    r ≠ 0 ∧ ((2 ^ p.U : ℕ) : ℤ) ∣ r ∧ ¬ (((2 ^ (p.U + p.L * p.D) : ℕ) : ℤ) ∣ r) := by
  rw [fourierCoeff_blockFun_eq] at h
  have hsum_ne : ∑ q ∈ Finset.range p.L,
      fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r ≠ 0 :=
    right_ne_zero_of_mul h
  obtain ⟨q, hq_mem, hq_ne⟩ := Finset.exists_ne_zero_of_sum_ne_zero hsum_ne
  rw [Finset.mem_range] at hq_mem
  obtain ⟨hr0, hdvd_q, hndvd_q⟩ := fourierCoeff_dilatedSpike_support p.hd hq_ne
  have hdvd_U : ((2 ^ p.U : ℕ) : ℤ) ∣ r := by
    have hpow : ((2 ^ p.U : ℕ) : ℤ) ∣ ((2 ^ (p.U + q * p.D) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 (Nat.le_add_right p.U (q * p.D))
    exact dvd_trans hpow hdvd_q
  have hndvd_UL : ¬ (((2 ^ (p.U + p.L * p.D) : ℕ) : ℤ) ∣ r) := by
    intro hUL
    have hexp : p.U + q * p.D + p.d ≤ p.U + p.L * p.D := by
      have h1 : q + 1 ≤ p.L := hq_mem
      have h2 : (q + 1) * p.D ≤ p.L * p.D := Nat.mul_le_mul_right p.D h1
      have h3 : q * p.D + p.d ≤ (q + 1) * p.D := by
        rw [Nat.add_mul, one_mul]
        have := p.hD
        omega
      omega
    have hpow : ((2 ^ (p.U + q * p.D + p.d) : ℕ) : ℤ) ∣ ((2 ^ (p.U + p.L * p.D) : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hexp
    exact hndvd_q (dvd_trans hpow hUL)
  exact ⟨hr0, hdvd_U, hndvd_UL⟩

@[category API, AMS 42]
private lemma norm_sq_fourierCoeff_blockFun_eq (p : BlockParams) (r : ℤ) :
    ‖fourierCoeff (blockFun p) r‖ ^ 2 =
      (p.lam / (p.L : ℝ)) *
        ∑ q ∈ Finset.range p.L,
          ‖fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r‖ ^ 2 := by
  rw [fourierCoeff_blockFun_eq, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hlamL_nn : 0 ≤ p.lam / (p.L : ℝ) := by
    unfold BlockParams.lam
    positivity
  rw [Real.sq_sqrt hlamL_nn]
  congr 1
  by_cases hex : ∃ q ∈ Finset.range p.L,
      fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r ≠ 0
  · rcases hex with ⟨q₀, hq₀_mem, hq₀_ne⟩
    have hzero : ∀ q ∈ Finset.range p.L, q ≠ q₀ →
        fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r = 0 := by
      intro q _ hne
      by_contra hq_ne
      exact fourierCoeff_block_spike_disjoint p hne hq_ne hq₀_ne
    rw [Finset.sum_eq_single q₀ (fun q hq hne => hzero q hq hne) (fun h => absurd hq₀_mem h)]
    rw [Finset.sum_eq_single q₀
      (fun q hq hne => by simp [hzero q hq hne]) (fun h => absurd hq₀_mem h)]
  · push Not at hex
    rw [Finset.sum_eq_zero hex, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    symm
    exact Finset.sum_eq_zero fun q hq => by simp [hex q hq]

@[category API, AMS 42]
lemma norm_blockLp_sq (p : BlockParams) :
    ‖blockLp p‖ ^ 2 = p.lam := by
  have hparseval : HasSum (fun r : ℤ => ‖fourierCoeff (blockFun p) r‖ ^ 2)
      (‖blockLp p‖ ^ 2) := by
    rw [blockLp, norm_sq_toLp_eq_integral (memLp_blockFun p)]
    exact hasSum_norm_sq_fourierCoeff (memLp_blockFun p)
  rw [← hparseval.tsum_eq]
  simp_rw [norm_sq_fourierCoeff_blockFun_eq p]
  rw [tsum_mul_left, Summable.tsum_finsetSum
    (fun q _ => (hasSum_norm_sq_fourierCoeff_dilatedSpike (v := p.U + q * p.D) p.hd).summable)]
  have h1 : ∀ q ∈ Finset.range p.L,
      ∑' r : ℤ, ‖fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r‖ ^ 2 = 1 :=
    fun q _ => (hasSum_norm_sq_fourierCoeff_dilatedSpike (v := p.U + q * p.D) p.hd).tsum_eq
  rw [Finset.sum_congr rfl h1, Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_one]
  have hL : (p.L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp p.hL)
  exact div_mul_cancel₀ p.lam hL

@[category API, AMS 42]
private lemma sqrt_lam_div_L_mul_L_mul_spikeG_le (p : BlockParams) :
    Real.sqrt (p.lam / (p.L : ℝ)) * ((p.L : ℝ) * spikeG p.d) ≤ p.lam / 400 := by
  have hT_pos : (0 : ℝ) < (p.T : ℝ) := Nat.cast_pos.mpr p.hT
  have hL_pos : (0 : ℝ) < (p.L : ℝ) := Nat.cast_pos.mpr p.hL
  have hlam_pos : 0 < p.lam := by unfold BlockParams.lam; positivity
  have hpos_d : (0 : ℝ) < (2 : ℝ) ^ p.d - 1 := two_pow_sub_one_pos p.hd
  have hlo : (640000 : ℝ) * (p.L : ℝ) * (p.T : ℝ) ≤ (2 : ℝ) ^ p.d := by
    exact_mod_cast p.h2d_lo
  have h160k : (160000 : ℝ) * (p.L : ℝ) * (p.T : ℝ) ≤ (2 : ℝ) ^ p.d - 1 := by
    have hLT : (1 : ℝ) ≤ (p.L : ℝ) * (p.T : ℝ) := by
      have : 1 ≤ p.L * p.T := Nat.mul_pos p.hL p.hT
      exact_mod_cast this
    nlinarith
  have hsq : (Real.sqrt (p.lam / (p.L : ℝ)) * ((p.L : ℝ) * spikeG p.d)) ^ 2 ≤
      (p.lam / 400) ^ 2 := by
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), spikeG, div_pow, one_pow,
      Real.sq_sqrt hpos_d.le]
    unfold BlockParams.lam
    rw [show ((1 / (p.T : ℝ)) / (p.L : ℝ)) * ((p.L : ℝ) ^ 2 * (1 / ((2 : ℝ) ^ p.d - 1))) =
        (p.L : ℝ) / ((p.T : ℝ) * ((2 : ℝ) ^ p.d - 1)) by
        field_simp [hT_pos.ne', hL_pos.ne', hpos_d.ne'],
      show ((1 / (p.T : ℝ)) / 400) ^ 2 = 1 / (160000 * (p.T : ℝ) ^ 2) by
        field_simp [hT_pos.ne']; ring]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hlhs_nn : 0 ≤ Real.sqrt (p.lam / (p.L : ℝ)) * ((p.L : ℝ) * spikeG p.d) := by
    have := spikeG_pos p.hd
    positivity
  nlinarith [sq_nonneg (Real.sqrt (p.lam / (p.L : ℝ)) * ((p.L : ℝ) * spikeG p.d) - p.lam / 400)]

@[category API, AMS 42]
lemma blockReal_lower_floor (p : BlockParams) (x : AddCircle (1 : ℝ)) :
    -(p.lam / 400) ≤ blockReal p x := by
  unfold blockReal
  have hsum : -((p.L : ℝ) * spikeG p.d) ≤
      ∑ q ∈ Finset.range p.L, phiReal p.d ((2 ^ (p.U + q * p.D) : ℕ) • x) := by
    calc
      -((p.L : ℝ) * spikeG p.d)
        = ∑ _q ∈ Finset.range p.L, (-spikeG p.d) := by
            simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ Finset.range p.L, phiReal p.d ((2 ^ (p.U + q * p.D) : ℕ) • x) :=
            Finset.sum_le_sum fun q _ => phiReal_ge_neg_spikeG p.hd _
  have hmul := mul_le_mul_of_nonneg_left hsum (Real.sqrt_nonneg (p.lam / (p.L : ℝ)))
  linarith [sqrt_lam_div_L_mul_L_mul_spikeG_le p]

@[category API, AMS 42]
theorem tsum_tail_blockFun (p : BlockParams) {N : ℕ} (hN : 1 ≤ N) :
    ∑' (r : {r : ℤ // (N : ℤ) < |r|}), ‖fourierCoeff (blockFun p) r.1‖ ^ 2 ≤
      4 * p.lam * min 1 ((p.Q : ℝ) / (N : ℝ)) := by
  simp_rw [norm_sq_fourierCoeff_blockFun_eq p]
  have hsumm : ∀ q ∈ Finset.range p.L,
      Summable (fun r : {r : ℤ // (N : ℤ) < |r|} =>
        ‖fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r.1‖ ^ 2) := by
    intro q _
    exact (hasSum_norm_sq_fourierCoeff_dilatedSpike (v := p.U + q * p.D) p.hd).summable.subtype _
  rw [tsum_mul_left, Summable.tsum_finsetSum hsumm]
  have hterm : ∀ q ∈ Finset.range p.L,
      ∑' (r : {r : ℤ // (N : ℤ) < |r|}),
        ‖fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r.1‖ ^ 2 ≤
      4 * min 1 ((p.Q : ℝ) / (N : ℝ)) := by
    intro q hq
    rw [Finset.mem_range] at hq
    have h1 := tsum_tail_dilatedSpike (d := p.d) (v := p.U + q * p.D) p.hd hN
    have hexp : p.d + (p.U + q * p.D) ≤ p.E := by
      have hqL : q * p.D ≤ p.L * p.D := Nat.mul_le_mul_right p.D hq.le
      unfold BlockParams.E
      omega
    have hpow : (2 : ℝ) ^ (p.d + (p.U + q * p.D)) ≤ (p.Q : ℝ) := by
      have : (2 : ℕ) ^ (p.d + (p.U + q * p.D)) ≤ 2 ^ p.E :=
        Nat.pow_le_pow_right (by decide) hexp
      exact_mod_cast this
    have hdiv : (2 : ℝ) ^ (p.d + (p.U + q * p.D)) / (N : ℝ) ≤ (p.Q : ℝ) / (N : ℝ) :=
      div_le_div_of_nonneg_right hpow (Nat.cast_nonneg N)
    have hmin : min (1 : ℝ) ((2 : ℝ) ^ (p.d + (p.U + q * p.D)) / (N : ℝ)) ≤
        min 1 ((p.Q : ℝ) / (N : ℝ)) := min_le_min_left 1 hdiv
    linarith
  have hlamL_nn : 0 ≤ p.lam / (p.L : ℝ) := by
    unfold BlockParams.lam
    positivity
  calc
    (p.lam / (p.L : ℝ)) *
        ∑ q ∈ Finset.range p.L,
          ∑' (r : {r : ℤ // (N : ℤ) < |r|}),
            ‖fourierCoeff (fun x => phiC p.d ((2 ^ (p.U + q * p.D) : ℕ) • x)) r.1‖ ^ 2
      ≤ (p.lam / (p.L : ℝ)) * ∑ _q ∈ Finset.range p.L, (4 * min 1 ((p.Q : ℝ) / (N : ℝ))) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm) hlamL_nn
    _ = (p.lam / (p.L : ℝ)) * ((p.L : ℝ) * (4 * min 1 ((p.Q : ℝ) / (N : ℝ)))) := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    _ = 4 * p.lam * min 1 ((p.Q : ℝ) / (N : ℝ)) := by
        have hL : (p.L : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.one_le_iff_ne_zero.mp p.hL)
        field_simp [hL]

@[category API, AMS 42]
theorem blockReal_ge_of_central_hit (p : BlockParams) {M ℓ h₀ : ℕ}
    (hℓ : 1 ≤ ℓ) (h₀_lo : ℓ - 1 ≤ h₀) (h₀_hi : h₀ < p.L)
    {x : AddCircle (1 : ℝ)} (hx : x ∈ spikeHit (p.U + M + h₀ * p.D) p.d)
    {r : ℕ} (hr : r < ℓ) :
    (200 : ℝ) ≤ blockReal p ((2 ^ (M + r * p.D) : ℕ) • x) := by
  set q₀ : ℕ := h₀ - r
  have hr_le_h₀ : r ≤ h₀ := by omega
  have hq₀_lt : q₀ < p.L := by omega
  have hq₀_mem : q₀ ∈ Finset.range p.L := Finset.mem_range.mpr hq₀_lt
  have hq₀_hit :
      phiReal p.d ((2 ^ (p.U + q₀ * p.D) : ℕ) • ((2 ^ (M + r * p.D) : ℕ) • x)) = spikeH p.d := by
    rw [← mul_smul, ← pow_add]
    have hexp : p.U + q₀ * p.D + (M + r * p.D) = p.U + M + h₀ * p.D := by
      have hadd : q₀ * p.D + r * p.D = h₀ * p.D := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hr_le_h₀]
      omega
    rw [hexp]
    exact phiReal_eq_spikeH_of_mem hx
  have hsum_ge :
      spikeH p.d - (p.L : ℝ) * spikeG p.d ≤
        ∑ q ∈ Finset.range p.L,
          phiReal p.d ((2 ^ (p.U + q * p.D) : ℕ) • ((2 ^ (M + r * p.D) : ℕ) • x)) := by
    rw [← Finset.add_sum_erase _ _ hq₀_mem, hq₀_hit]
    have herase :
        -((p.L : ℝ) * spikeG p.d) ≤
          ∑ q ∈ (Finset.range p.L).erase q₀,
            phiReal p.d ((2 ^ (p.U + q * p.D) : ℕ) • ((2 ^ (M + r * p.D) : ℕ) • x)) := by
      calc
        -((p.L : ℝ) * spikeG p.d)
          ≤ -((((Finset.range p.L).erase q₀).card : ℝ) * spikeG p.d) := by
              have hcard : (((Finset.range p.L).erase q₀).card : ℝ) ≤ (p.L : ℝ) := by
                have := Finset.card_erase_le (s := Finset.range p.L) (a := q₀)
                rw [Finset.card_range] at this
                exact_mod_cast this
              nlinarith [spikeG_pos p.hd]
        _ = ∑ _q ∈ (Finset.range p.L).erase q₀, (-spikeG p.d) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ (Finset.range p.L).erase q₀,
              phiReal p.d ((2 ^ (p.U + q * p.D) : ℕ) • ((2 ^ (M + r * p.D) : ℕ) • x)) :=
              Finset.sum_le_sum fun q _ => phiReal_ge_neg_spikeG p.hd _
    linarith
  have hpos_part : (201 : ℝ) ≤ Real.sqrt (p.lam / (p.L : ℝ)) * spikeH p.d := by
    have hT_pos : (0 : ℝ) < (p.T : ℝ) := Nat.cast_pos.mpr p.hT
    have hL_pos : (0 : ℝ) < (p.L : ℝ) := Nat.cast_pos.mpr p.hL
    have hpos_d : (0 : ℝ) < (2 : ℝ) ^ p.d - 1 := two_pow_sub_one_pos p.hd
    have hlo : (640000 : ℝ) * (p.L : ℝ) * (p.T : ℝ) ≤ (2 : ℝ) ^ p.d := by
      exact_mod_cast p.h2d_lo
    have hLT : (1 : ℝ) ≤ (p.L : ℝ) * (p.T : ℝ) := by
      have : 1 ≤ p.L * p.T := Nat.mul_pos p.hL p.hT
      exact_mod_cast this
    have hsq : (201 : ℝ) ^ 2 ≤ (Real.sqrt (p.lam / (p.L : ℝ)) * spikeH p.d) ^ 2 := by
      rw [mul_pow, Real.sq_sqrt (by unfold BlockParams.lam; positivity), spikeH,
        Real.sq_sqrt hpos_d.le]
      unfold BlockParams.lam
      rw [show (1 / (p.T : ℝ)) / (p.L : ℝ) * ((2 : ℝ) ^ p.d - 1) =
          ((2 : ℝ) ^ p.d - 1) / ((p.L : ℝ) * (p.T : ℝ)) by
          field_simp [hT_pos.ne', hL_pos.ne']]
      rw [le_div_iff₀ (by positivity)]
      nlinarith
    have hrhs_nn : 0 ≤ Real.sqrt (p.lam / (p.L : ℝ)) * spikeH p.d := by
      have := spikeH_pos p.hd
      positivity
    nlinarith [sq_nonneg (Real.sqrt (p.lam / (p.L : ℝ)) * spikeH p.d - 201)]
  have hlam_le_one : p.lam ≤ 1 := by
    unfold BlockParams.lam
    have hT1 : (1 : ℝ) ≤ (p.T : ℝ) := by exact_mod_cast p.hT
    exact div_le_one_of_le₀ hT1 (by positivity)
  have hneg_part : Real.sqrt (p.lam / (p.L : ℝ)) * ((p.L : ℝ) * spikeG p.d) ≤ 1 := by
    linarith [sqrt_lam_div_L_mul_L_mul_spikeG_le p]
  unfold blockReal
  have hmul := mul_le_mul_of_nonneg_left hsum_ge (Real.sqrt_nonneg (p.lam / (p.L : ℝ)))
  rw [mul_sub] at hmul
  linarith

end -- Spikes.lean

section -- MainHelpers.lean

open MeasureTheory Filter Topology Asymptotics Finset
open scoped ENNReal

/- ## 1. Infinitely Many Good Stages Almost Everywhere -/

/-- Almost every `x : AddCircle (1 : ℝ)` hits a central dyadic window in infinitely many stages. -/
@[category API, AMS 42]
theorem ae_infinitely_many_good_stages :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      ∀ K : ℕ, ∃ k ≥ K, ∃ t < stageT k,
        ∃ h₀ ∈ Finset.Ico (stageEll k t - 1) (stageL k),
          x ∈ spikeHit (stageU k + stageM k t + h₀ * stageD_step k) (stageD_depth k) := by
  rw [MeasureTheory.ae_all_iff]
  intro K
  rw [MeasureTheory.ae_iff]
  let bad : Set (AddCircle (1 : ℝ)) :=
    {x | ¬ ∃ k ≥ K, ∃ t < stageT k,
      ∃ h₀ ∈ Finset.Ico (stageEll k t - 1) (stageL k),
        x ∈ spikeHit (stageU k + stageM k t + h₀ * stageD_step k) (stageD_depth k)}
  change AddCircle.haarAddCircle (T := (1 : ℝ)) bad = 0
  have hle_pow : ∀ M : ℕ,
      AddCircle.haarAddCircle (T := (1 : ℝ)) bad ≤ ENNReal.ofReal (stageFailureRatio ^ M) := by
    intro M
    have hsub : bad ⊆ ⋂ w ∈ centralWindows K M, (spikeHit w.1 w.2)ᶜ := by
      intro x hx
      simp only [Set.mem_iInter, Set.mem_compl_iff]
      intro w hw hhit
      rw [mem_centralWindows_iff] at hw
      rcases hw with ⟨k, hk, t, ht, h₀, hh₀, rfl⟩
      rw [Finset.mem_Ico] at hk
      exact hx ⟨k, hk.1, t, ht, h₀, hh₀, hhit⟩
    calc AddCircle.haarAddCircle (T := (1 : ℝ)) bad
        ≤ AddCircle.haarAddCircle (T := (1 : ℝ))
            (⋂ w ∈ centralWindows K M, (spikeHit w.1 w.2)ᶜ) := measure_mono hsub
      _ = ENNReal.ofReal (((centralWindows K M).map (fun w => (1 : ℝ) - (2 : ℝ)⁻¹ ^ w.2)).prod) :=
          haarAddCircle_iInter_spikeHit_compl (centralWindows K M)
            (centralWindows_pos K M) (centralWindows_pairwise K M)
      _ ≤ ENNReal.ofReal (stageFailureRatio ^ M) :=
          ENNReal.ofReal_le_ofReal (centralWindows_prod_le K M)
  have htend_real : Tendsto (fun M : ℕ => stageFailureRatio ^ M) atTop (𝓝 (0 : ℝ)) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one stageFailureRatio_mem.1 stageFailureRatio_mem.2
  have htend_enn :
      Tendsto (fun M : ℕ => ENNReal.ofReal (stageFailureRatio ^ M)) atTop (𝓝 (0 : ℝ≥0∞)) := by
    simpa [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend_real
  have hle_zero : AddCircle.haarAddCircle (T := (1 : ℝ)) bad ≤ 0 :=
    le_of_tendsto_of_tendsto' tendsto_const_nhds htend_enn hle_pow
  exact le_antisymm hle_zero bot_le

/- ## 2. Uniform Endpoint Fourier-Tail Asymptotic Bound -/

@[category API, AMS 42]
private lemma log_log_ge_one_of_ge_exp_exp_one {x : ℝ} (hx : Real.exp (Real.exp 1) ≤ x) :
    1 ≤ Real.log (Real.log x) := by
  have hlogx : Real.exp 1 ≤ Real.log x := by
    have h := Real.log_le_log (Real.exp_pos _) hx
    rwa [Real.log_exp] at h
  have h := Real.log_le_log (Real.exp_pos 1) hlogx
  rwa [Real.log_exp] at h

@[category API, AMS 42]
private lemma exists_stageQ_bracket {N : ℕ} (hN : stageQ 0 ≤ N) :
    ∃ k : ℕ, stageQ k ≤ N ∧ N < stageQ (k + 1) := by
  classical
  have hex : ∃ m : ℕ, N < stageQ m :=
    ⟨N + 1, lt_of_lt_of_le (Nat.lt_succ_self N) (stageQ_strictMono.id_le (N + 1))⟩
  let m := Nat.find hex
  have hm_spec : N < stageQ m := Nat.find_spec hex
  cases hm : m with
  | zero =>
    rw [hm] at hm_spec
    exact absurd hN (not_le_of_gt hm_spec)
  | succ k =>
    refine ⟨k, ?_, ?_⟩
    · have hmin := Nat.find_min hex (show k < m by omega)
      exact Nat.not_lt.mp hmin
    · rwa [← hm]

/-- Uniform endpoint bound: `√(tailSq N) = O(1 / (log log log N) ^ C)` for all `C > 0`. -/
@[category API, AMS 42]
theorem endpoint_tail_isBigO
    (tailSq : ℕ → ℝ)
    (htail_nonneg : ∀ N, 0 ≤ tailSq N)
    (htail_bound : ∀ N, 1 ≤ N →
      ∃ rho : ℕ → ℝ, Summable rho ∧ tailSq N ≤ ∑' k, rho k ∧
        ∀ k, 0 ≤ rho k ∧ rho k ≤ 4 * (1 / (stageT k : ℝ)) * min 1 ((stageQ k : ℝ) / (N : ℝ)))
    {C : ℝ} (hC : 0 < C) :
    (fun N : ℕ => Real.sqrt (tailSq N)) =O[Filter.atTop]
      (fun N : ℕ => 1 / (Real.log (Real.log (Real.log N))) ^ C) := by
  have hsqrt_bigO :
      (fun N : ℕ => Real.sqrt (tailSq N)) =O[Filter.atTop]
        (fun N : ℕ => 1 / Real.sqrt (Real.log (Real.log N))) := by
    rw [Asymptotics.isBigO_iff]
    refine ⟨Real.sqrt 160, Filter.eventually_atTop.mpr ⟨stageQ 0, fun N hN0 => ?_⟩⟩
    have hQ0_ge : Real.exp (Real.exp 1) ≤ (stageQ 0 : ℝ) := stageQ_zero_ge_exp_exp_one
    have hN_ge_ee : Real.exp (Real.exp 1) ≤ (N : ℝ) :=
      le_trans hQ0_ge (Nat.cast_le.mpr hN0)
    have h1_lt_ee : (1 : ℝ) < Real.exp (Real.exp 1) :=
      Real.one_lt_exp_iff.mpr (Real.exp_pos 1)
    have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le (Real.exp_pos _) hN_ge_ee
    have hN1 : 1 ≤ N := by
      have : (1 : ℝ) < (N : ℝ) := lt_of_lt_of_le h1_lt_ee hN_ge_ee
      exact_mod_cast le_of_lt this
    have hllN_ge : 1 ≤ Real.log (Real.log (N : ℝ)) := log_log_ge_one_of_ge_exp_exp_one hN_ge_ee
    have hllN_pos : 0 < Real.log (Real.log (N : ℝ)) := by linarith
    obtain ⟨k, hQk_le, hN_lt_Qsucc⟩ := exists_stageQ_bracket hN0
    obtain ⟨rho, hrho_sum, htail_le, hrho_spec⟩ := htail_bound N hN1
    have hsplit :
        (∑ i ∈ Finset.range (k + 1), rho i) + ∑' i : ℕ, rho (i + (k + 1)) = ∑' i : ℕ, rho i :=
      hrho_sum.sum_add_tsum_nat_add (k + 1)
    -- Past and current stages: `i ≤ k`.
    have hpast : ∑ i ∈ Finset.range (k + 1), rho i ≤ 80 / Real.log (Real.log (N : ℝ)) := by
      have hterm : ∀ i ∈ Finset.range (k + 1),
          rho i ≤ (4 / (N : ℝ)) * ((stageQ i : ℝ) / (stageT i : ℝ)) := by
        intro i _
        have h1 := (hrho_spec i).2
        have hcoef_nn : 0 ≤ 4 * (1 / (stageT i : ℝ)) :=
          mul_nonneg (by norm_num) (one_div_nonneg.mpr (Nat.cast_nonneg _))
        have h2 : 4 * (1 / (stageT i : ℝ)) * min 1 ((stageQ i : ℝ) / (N : ℝ)) ≤
            4 * (1 / (stageT i : ℝ)) * ((stageQ i : ℝ) / (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (min_le_right _ _) hcoef_nn
        have heq : 4 * (1 / (stageT i : ℝ)) * ((stageQ i : ℝ) / (N : ℝ)) =
            (4 / (N : ℝ)) * ((stageQ i : ℝ) / (stageT i : ℝ)) := by ring
        linarith
      have hsum1 : ∑ i ∈ Finset.range (k + 1), rho i ≤
          (4 / (N : ℝ)) * ∑ i ∈ Finset.range (k + 1), ((stageQ i : ℝ) / (stageT i : ℝ)) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum hterm
      have hsum2 : (4 / (N : ℝ)) * ∑ i ∈ Finset.range (k + 1), ((stageQ i : ℝ) / (stageT i : ℝ)) ≤
          8 * ((stageQ k : ℝ) / (N : ℝ)) / (stageT k : ℝ) := by
        have hmul := mul_le_mul_of_nonneg_left (sum_weighted_Q_le k) (by positivity : (0 : ℝ) ≤ 4 / (N : ℝ))
        have heq : (4 / (N : ℝ)) * (2 * ((stageQ k : ℝ) / (stageT k : ℝ))) =
            8 * ((stageQ k : ℝ) / (N : ℝ)) / (stageT k : ℝ) := by ring
        linarith
      have hQk_ge_ee : Real.exp (Real.exp 1) ≤ (stageQ k : ℝ) :=
        le_trans hQ0_ge (Nat.cast_le.mpr (stageQ_strictMono.monotone (Nat.zero_le k)))
      have hllQk_pos : 0 < Real.log (Real.log (stageQ k : ℝ)) := by
        have := log_log_ge_one_of_ge_exp_exp_one hQk_ge_ee
        linarith
      have hmono := monotoneOn_div_log_log hQk_ge_ee hN_ge_ee (Nat.cast_le.mpr hQk_le)
      have hratio : (stageQ k : ℝ) / (N : ℝ) ≤
          Real.log (Real.log (stageQ k : ℝ)) / Real.log (Real.log (N : ℝ)) := by
        rw [div_le_div_iff₀ hN_pos hllN_pos]
        have hcross := (div_le_div_iff₀ hllQk_pos hllN_pos).mp hmono
        linarith
      have hratio2 : (stageQ k : ℝ) / (N : ℝ) ≤
          (10 * (stageT k : ℝ)) / Real.log (Real.log (N : ℝ)) :=
        le_trans hratio (div_le_div_of_nonneg_right (log_log_stageQ_le k) (le_of_lt hllN_pos))
      have hTk_pos : (0 : ℝ) < (stageT k : ℝ) := by exact_mod_cast (stageT_pos k)
      have hsum3 : 8 * ((stageQ k : ℝ) / (N : ℝ)) / (stageT k : ℝ) ≤
          80 / Real.log (Real.log (N : ℝ)) := by
        have h1 : 8 * ((stageQ k : ℝ) / (N : ℝ)) / (stageT k : ℝ) ≤
            8 * ((10 * (stageT k : ℝ)) / Real.log (Real.log (N : ℝ))) / (stageT k : ℝ) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hratio2 (by norm_num)) (le_of_lt hTk_pos)
        have heq : 8 * ((10 * (stageT k : ℝ)) / Real.log (Real.log (N : ℝ))) / (stageT k : ℝ) =
            80 / Real.log (Real.log (N : ℝ)) := by
          field_simp [hTk_pos.ne', hllN_pos.ne']
          ring
        linarith
      exact le_trans hsum1 (le_trans hsum2 hsum3)
    -- Future stages: `i > k`.
    have hfuture : ∑' i : ℕ, rho (i + (k + 1)) ≤ 80 / Real.log (Real.log (N : ℝ)) := by
      have hsum_tail_rho : Summable (fun i : ℕ => rho (i + (k + 1))) :=
        (summable_nat_add_iff (k + 1)).mpr hrho_sum
      have hsum_tail_T : Summable (fun i : ℕ => 4 * ((1 : ℝ) / (stageT (k + 1 + i) : ℝ))) := by
        have h := (summable_nat_add_iff (k + 1)).mpr summable_inv_stageT
        exact (h.congr (fun i => by rw [add_comm])).mul_left 4
      have hpt : ∀ i : ℕ, rho (i + (k + 1)) ≤ 4 * ((1 : ℝ) / (stageT (k + 1 + i) : ℝ)) := by
        intro i
        have h1 := (hrho_spec (i + (k + 1))).2
        have hcoef_nn : 0 ≤ 4 * (1 / (stageT (i + (k + 1)) : ℝ)) :=
          mul_nonneg (by norm_num) (one_div_nonneg.mpr (Nat.cast_nonneg _))
        have h2 : 4 * (1 / (stageT (i + (k + 1)) : ℝ)) *
            min 1 ((stageQ (i + (k + 1)) : ℝ) / (N : ℝ)) ≤
            4 * (1 / (stageT (i + (k + 1)) : ℝ)) * 1 :=
          mul_le_mul_of_nonneg_left (min_le_left _ _) hcoef_nn
        have h3 : rho (i + (k + 1)) ≤ 4 * (1 / (stageT (i + (k + 1)) : ℝ)) := by
          rw [mul_one] at h2
          exact le_trans h1 h2
        exact le_trans h3 (le_of_eq (by rw [add_comm i (k + 1)]))
      have htsum1 : (∑' i : ℕ, rho (i + (k + 1))) ≤
          4 * ∑' i : ℕ, (1 : ℝ) / (stageT (k + 1 + i) : ℝ) := by
        rw [← tsum_mul_left]
        exact hsum_tail_rho.tsum_le_tsum hpt hsum_tail_T
      have htsum2 : 4 * (∑' i : ℕ, (1 : ℝ) / (stageT (k + 1 + i) : ℝ)) ≤
          8 / (stageT (k + 1) : ℝ) := by
        calc 4 * (∑' i : ℕ, (1 : ℝ) / (stageT (k + 1 + i) : ℝ))
            ≤ 4 * (2 * ((1 : ℝ) / (stageT (k + 1) : ℝ))) :=
              mul_le_mul_of_nonneg_left (tsum_tail_inv_stageT_le k) (by norm_num : (0 : ℝ) ≤ 4)
          _ = 8 / (stageT (k + 1) : ℝ) := by ring
      have hlogN_pos : 0 < Real.log (N : ℝ) := by
        have h := Real.log_le_log (Real.exp_pos _) hN_ge_ee
        rw [Real.log_exp] at h
        exact lt_of_lt_of_le (Real.exp_pos 1) h
      have hllN_le_Qsucc : Real.log (Real.log (N : ℝ)) ≤ 10 * (stageT (k + 1) : ℝ) := by
        have hN_le_Qsucc : (N : ℝ) ≤ (stageQ (k + 1) : ℝ) :=
          Nat.cast_le.mpr (le_of_lt hN_lt_Qsucc)
        have hlog_le : Real.log (N : ℝ) ≤ Real.log (stageQ (k + 1) : ℝ) :=
          Real.log_le_log hN_pos hN_le_Qsucc
        have hll_le : Real.log (Real.log (N : ℝ)) ≤ Real.log (Real.log (stageQ (k + 1) : ℝ)) :=
          Real.log_le_log hlogN_pos hlog_le
        exact le_trans hll_le (log_log_stageQ_le (k + 1))
      have hTsucc_pos : (0 : ℝ) < (stageT (k + 1) : ℝ) := by exact_mod_cast (stageT_pos (k + 1))
      have htsum3 : 8 / (stageT (k + 1) : ℝ) ≤ 80 / Real.log (Real.log (N : ℝ)) := by
        rw [div_le_div_iff₀ hTsucc_pos hllN_pos]
        linarith
      exact le_trans htsum1 (le_trans htsum2 htsum3)
    -- Combine past + current + future and take square roots.
    have htotal : tailSq N ≤ 160 / Real.log (Real.log (N : ℝ)) := by
      calc tailSq N
          ≤ (∑ i ∈ Finset.range (k + 1), rho i) + ∑' i : ℕ, rho (i + (k + 1)) := by
              rwa [hsplit]
        _ ≤ 80 / Real.log (Real.log (N : ℝ)) + 80 / Real.log (Real.log (N : ℝ)) :=
            add_le_add hpast hfuture
        _ = 160 / Real.log (Real.log (N : ℝ)) := by ring
    have hsqrt_le : Real.sqrt (tailSq N) ≤
        Real.sqrt 160 * (1 / Real.sqrt (Real.log (Real.log (N : ℝ)))) := by
      calc Real.sqrt (tailSq N)
          ≤ Real.sqrt (160 / Real.log (Real.log (N : ℝ))) := Real.sqrt_le_sqrt htotal
        _ = Real.sqrt 160 / Real.sqrt (Real.log (Real.log (N : ℝ))) :=
            Real.sqrt_div (by norm_num) _
        _ = Real.sqrt 160 * (1 / Real.sqrt (Real.log (Real.log (N : ℝ)))) := by ring
    have _ := htail_nonneg N
    rw [Real.norm_of_nonneg (Real.sqrt_nonneg _), Real.norm_of_nonneg (by positivity)]
    exact hsqrt_le
  exact hsqrt_bigO.trans (isBigO_inv_sqrt_log_log_of_pos hC)

/- ## 3. Divergence and Good-Trial Average Lower Bound Helpers -/

/-- A sequence of complex numbers whose real part is frequently `≥ 100` cannot tend to `0`. -/
@[category API, AMS 42]
theorem not_tendsto_zero_of_frequently_re_ge
    {u : ℕ → ℂ} (h : ∀ K : ℕ, ∃ N ≥ K, (100 : ℝ) ≤ (u N).re) :
    ¬ Filter.Tendsto u Filter.atTop (𝓝 (0 : ℂ)) := by
  intro ht
  have hre : Filter.Tendsto (fun N : ℕ => (u N).re) Filter.atTop (𝓝 (0 : ℝ)) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp ht
  have hev : ∀ᶠ N : ℕ in Filter.atTop, (u N).re < 100 :=
    hre.eventually (Iio_mem_nhds (by norm_num : (0 : ℝ) < 100))
  rcases Filter.eventually_atTop.mp hev with ⟨K, hK⟩
  rcases h K with ⟨N, hNK, hge⟩
  linarith [hK N hNK]

/-- On a good trial `(k, t)` where the prefix and remainder stay `≥ -1` and the active block
stays `≥ 200` across the entire trial of length `stageEll k t`, the Cesàro average at
`stageNtrial k t` has real part `≥ 100`. -/
@[category API, AMS 42]
theorem avg_re_ge_hundred_of_good_trial
    (k t : ℕ) (f_val F_k_val : ℕ → ℂ)
    (hpre : ∀ j < stagePtrial k t, (-1 : ℝ) ≤ (f_val j).re)
    (hrem : ∀ r < stageEll k t, (-1 : ℝ) ≤ (f_val (stagePtrial k t + r) - F_k_val r).re)
    (hblock : ∀ r < stageEll k t, (200 : ℝ) ≤ (F_k_val r).re) :
    (100 : ℝ) ≤
      ((∑ j ∈ Finset.range (stageNtrial k t), f_val j) / (stageNtrial k t : ℂ)).re := by
  have hNpos_nat : 1 ≤ stageNtrial k t := stageNtrial_pos k t
  have hNpos : (0 : ℝ) < (stageNtrial k t : ℝ) := by exact_mod_cast hNpos_nat
  have hre_div :
      ((∑ j ∈ Finset.range (stageNtrial k t), f_val j) / (stageNtrial k t : ℂ)).re =
        (∑ j ∈ Finset.range (stageNtrial k t), (f_val j).re) / (stageNtrial k t : ℝ) := by
    have hcoe : (stageNtrial k t : ℂ) = ((stageNtrial k t : ℝ) : ℂ) := by norm_cast
    rw [hcoe, Complex.div_ofReal_re, Complex.re_sum]
  rw [hre_div, le_div_iff₀ hNpos]
  have hsplit :
      ∑ j ∈ Finset.range (stageNtrial k t), (f_val j).re =
        (∑ j ∈ Finset.range (stagePtrial k t), (f_val j).re) +
          ∑ r ∈ Finset.range (stageEll k t), (f_val (stagePtrial k t + r)).re := by
    unfold stageNtrial
    exact Finset.sum_range_add (fun j => (f_val j).re) (stagePtrial k t) (stageEll k t)
  have hsum_pre : -(stagePtrial k t : ℝ) ≤ ∑ j ∈ Finset.range (stagePtrial k t), (f_val j).re := by
    have h := Finset.sum_le_sum (s := Finset.range (stagePtrial k t))
      (f := fun _ => (-1 : ℝ)) (g := fun j => (f_val j).re)
      (fun j hj => hpre j (Finset.mem_range.mp hj))
    simpa using h
  have hsum_trial :
      199 * (stageEll k t : ℝ) ≤
        ∑ r ∈ Finset.range (stageEll k t), (f_val (stagePtrial k t + r)).re := by
    have h := Finset.sum_le_sum (s := Finset.range (stageEll k t))
      (f := fun _ => (199 : ℝ)) (g := fun r => (f_val (stagePtrial k t + r)).re)
      (fun r hr => by
        have hr' : r < stageEll k t := Finset.mem_range.mp hr
        have h1 := hrem r hr'
        have h2 := hblock r hr'
        rw [Complex.sub_re] at h1
        linarith)
    simpa [mul_comm] using h
  have hN_eq : (stageNtrial k t : ℝ) = (stagePtrial k t : ℝ) + (stageEll k t : ℝ) := by
    unfold stageNtrial
    push_cast
    rfl
  have hratio : (20 : ℝ) * (stageNtrial k t : ℝ) ≤ 21 * (stageEll k t : ℝ) := by
    exact_mod_cast (stageNtrial_le_ratio k t)
  linarith

end -- MainHelpers.lean

section -- Main.lean

open MeasureTheory AddCircle Filter Topology Asymptotics Finset
open scoped ENNReal

/- ## 1. Stage Blocks and `L²` Counterexample Series -/

/-- Block parameters instantiated for stage `k`. -/
def stageBlockParams (k : ℕ) : BlockParams where
  T := stageT k
  L := stageL k
  d := stageD_depth k
  D := stageD_step k
  U := stageU k
  hT := stageT_pos k
  hL := stageL_pos k
  hd := stageD_depth_ge_one k
  hD := le_rfl
  h2d_lo := (two_pow_depth_bounds k).1.le

/-- Pointwise representative of the `k`-th spike block. -/
noncomputable def stageF (k : ℕ) : AddCircle (1 : ℝ) → ℂ :=
  blockFun (stageBlockParams k)

/-- `L²` element of the `k`-th spike block. -/
noncomputable def stageFLp (k : ℕ) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  blockLp (stageBlockParams k)

@[category API, AMS 42]
lemma norm_stageFLp (k : ℕ) : ‖stageFLp k‖ = 1 / Real.sqrt (stageT k : ℝ) := by
  have hsq : ‖stageFLp k‖ ^ 2 = 1 / (stageT k : ℝ) := norm_blockLp_sq (stageBlockParams k)
  calc
    ‖stageFLp k‖ = Real.sqrt (‖stageFLp k‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
    _ = Real.sqrt (1 / (stageT k : ℝ)) := by rw [hsq]
    _ = 1 / Real.sqrt (stageT k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

@[category API, AMS 42]
lemma summable_stageFLp : Summable stageFLp :=
  Summable.of_norm (summable_inv_sqrt_stageT.congr fun k => (norm_stageFLp k).symm)

/-- Counterexample `f ∈ L²(AddCircle 1)` built as the norm-convergent sum of spike blocks. -/
noncomputable def counterexampleF :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  ∑' k : ℕ, stageFLp k

/- ## 2. Fourier Coefficients, Zero Integral, and Uniform Fourier-Tail Decay -/

@[category API, AMS 42]
private lemma fourierCoeff_tsum
    {g : ℕ → MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))}
    (hg : Summable g) (r : ℤ) :
    fourierCoeff (⇑(∑' k : ℕ, g k) : AddCircle (1 : ℝ) → ℂ) r =
      ∑' k : ℕ, fourierCoeff (⇑(g k) : AddCircle (1 : ℝ) → ℂ) r := by
  have heq : ∀ f : MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))),
      fourierCoeff (⇑f : AddCircle (1 : ℝ) → ℂ) r =
        innerSL ℂ (fourierBasis (T := (1 : ℝ)) r) f := by
    intro f
    rw [← fourierBasis_repr, HilbertBasis.repr_apply_apply, innerSL_apply_apply]
  rw [heq (∑' k : ℕ, g k)]
  simp_rw [heq]
  exact (innerSL ℂ (fourierBasis (T := (1 : ℝ)) r)).map_tsum hg

@[category API, AMS 42]
lemma fourierCoeff_counterexampleF (r : ℤ) :
    fourierCoeff counterexampleF r = ∑' k : ℕ, fourierCoeff (stageF k) r := by
  unfold counterexampleF
  rw [fourierCoeff_tsum summable_stageFLp r]
  congr 1
  ext k
  exact fourierCoeff_blockLp (stageBlockParams k) r

@[category API, AMS 42]
lemma integral_counterexampleF_eq_zero :
    ∫ t, counterexampleF t ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) = 0 := by
  have h0 : fourierCoeff counterexampleF 0 =
      ∫ t, counterexampleF t ∂(AddCircle.haarAddCircle (T := (1 : ℝ))) := by
    simp [fourierCoeff]
  rw [← h0, fourierCoeff_counterexampleF 0]
  simp [stageF, fourierCoeff_blockFun_zero]

@[category API, AMS 42]
private lemma fourierCoeff_stageF_disjoint {k₁ k₂ : ℕ} (hne : k₁ ≠ k₂) {r : ℤ}
    (h1 : fourierCoeff (stageF k₁) r ≠ 0) (h2 : fourierCoeff (stageF k₂) r ≠ 0) :
    False := by
  have aux : ∀ a b : ℕ, a < b →
      fourierCoeff (stageF a) r ≠ 0 → fourierCoeff (stageF b) r ≠ 0 → False := by
    intro a b hab ha hb
    obtain ⟨_, _, hndvd_a⟩ := fourierCoeff_blockFun_support (stageBlockParams a) ha
    obtain ⟨_, hdvd_b, _⟩ := fourierCoeff_blockFun_support (stageBlockParams b) hb
    have hexp : stageU a + stageL a * stageD_step a ≤ stageU b :=
      stageU_add_LD_le_of_lt hab
    have hpow_dvd : ((2 ^ (stageU a + stageL a * stageD_step a) : ℕ) : ℤ) ∣
        ((2 ^ stageU b : ℕ) : ℤ) := by
      exact_mod_cast Nat.pow_dvd_pow 2 hexp
    exact hndvd_a (dvd_trans hpow_dvd hdvd_b)
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact aux k₁ k₂ hlt h1 h2
  · exact aux k₂ k₁ hgt h2 h1

@[category API, AMS 42]
private lemma norm_sq_fourierCoeff_counterexampleF (r : ℤ) :
    ‖fourierCoeff counterexampleF r‖ ^ 2 = ∑' k : ℕ, ‖fourierCoeff (stageF k) r‖ ^ 2 := by
  rw [fourierCoeff_counterexampleF r]
  by_cases hex : ∃ k₀ : ℕ, fourierCoeff (stageF k₀) r ≠ 0
  · rcases hex with ⟨k₀, hk₀⟩
    have hzero : ∀ k : ℕ, k ≠ k₀ → fourierCoeff (stageF k) r = 0 := by
      intro k hne
      by_contra hne0
      exact fourierCoeff_stageF_disjoint hne hne0 hk₀
    rw [tsum_eq_single k₀ hzero, tsum_eq_single k₀ (fun k hne => by simp [hzero k hne])]
  · push Not at hex
    simp [hex]

@[category API, AMS 42]
private lemma summable_norm_sq_fourierCoeff_stageF (k : ℕ) :
    Summable (fun r : ℤ => ‖fourierCoeff (stageF k) r‖ ^ 2) := by
  have h1 : HasSum (fun i : ℤ => ‖fourierBasis.repr (stageFLp k) i‖ ^ 2)
      (‖fourierBasis.repr (stageFLp k)‖ ^ 2) := by
    apply_mod_cast lp.hasSum_norm (by simp) (fourierBasis.repr (stageFLp k))
  exact h1.summable.congr fun i => by
    rw [fourierBasis_repr, stageFLp, fourierCoeff_blockLp]
    rfl

@[category API, AMS 42]
lemma counterexampleF_fourierTail_isBigO {C : ℝ} (hC : 0 < C) :
    (fun N : ℕ => (MeasureTheory.eLpNorm
        (⇑counterexampleF - Erdos996.fourierPartial counterexampleF N) 2
        (AddCircle.haarAddCircle (T := (1 : ℝ)))).toReal) =O[Filter.atTop]
      (fun N : ℕ => 1 / (Real.log (Real.log (Real.log N))) ^ C) := by
  let tailSq : ℕ → ℝ := fun N =>
    (MeasureTheory.eLpNorm
        (⇑counterexampleF - Erdos996.fourierPartial counterexampleF N) 2
        (AddCircle.haarAddCircle (T := (1 : ℝ)))).toReal ^ 2
  have hbigO := endpoint_tail_isBigO tailSq (fun _ => sq_nonneg _) (fun N hN => by
    let rho : ℕ → ℝ := fun k =>
      ∑' r : {r : ℤ // (N : ℤ) < |r|}, ‖fourierCoeff (stageF k) r.1‖ ^ 2
    have hrho_spec : ∀ k : ℕ,
        0 ≤ rho k ∧ rho k ≤ 4 * (1 / (stageT k : ℝ)) * min 1 ((stageQ k : ℝ) / (N : ℝ)) := by
      intro k
      refine ⟨tsum_nonneg fun _ => sq_nonneg _, ?_⟩
      exact tsum_tail_blockFun (stageBlockParams k) hN
    have hrho_sum : Summable rho := by
      refine Summable.of_nonneg_of_le (fun k => (hrho_spec k).1) (fun k => ?_)
        (summable_inv_stageT.mul_left 4)
      have h1 := (hrho_spec k).2
      have hcoef : 0 ≤ 4 * ((1 : ℝ) / (stageT k : ℝ)) := by positivity
      have h2 := mul_le_mul_of_nonneg_left (min_le_left (1 : ℝ) ((stageQ k : ℝ) / (N : ℝ))) hcoef
      linarith
    have hprod_sum : Summable (Function.uncurry
        (fun (k : ℕ) (r : {r : ℤ // (N : ℤ) < |r|}) => ‖fourierCoeff (stageF k) r.1‖ ^ 2)) := by
      refine (summable_prod_of_nonneg (fun _ => sq_nonneg _)).mpr ⟨?_, hrho_sum⟩
      intro k
      exact (summable_norm_sq_fourierCoeff_stageF k).subtype _
    refine ⟨rho, hrho_sum, ?_, hrho_spec⟩
    have hparseval : tailSq N =
        ∑' r : {r : ℤ // (N : ℤ) < |r|}, ‖fourierCoeff counterexampleF r.1‖ ^ 2 :=
      eLpNorm_sub_fourierPartial_toReal_sq counterexampleF N
    rw [hparseval]
    simp_rw [norm_sq_fourierCoeff_counterexampleF]
    exact le_of_eq hprod_sum.tsum_comm) hC
  refine hbigO.congr' (Filter.Eventually.of_forall fun N => ?_) Filter.EventuallyEq.rfl
  exact Real.sqrt_sq ENNReal.toReal_nonneg

/- ## 3. Full-Measure Uniform Lower-Floor Set `Ω₁` -/

private noncomputable def partialSumLp (M : ℕ) :
    MeasureTheory.Lp ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ))) :=
  ∑ k ∈ Finset.range M, stageFLp k

@[category API, AMS 42]
private lemma coeFn_partialSumLp_eq_ae (M : ℕ) :
    (⇑(partialSumLp M) : AddCircle (1 : ℝ) → ℂ) =ᵐ[AddCircle.haarAddCircle (T := (1 : ℝ))]
      fun y => ∑ k ∈ Finset.range M, stageF k y := by
  induction M with
  | zero =>
    unfold partialSumLp
    filter_upwards [Lp.coeFn_zero ℂ 2 (AddCircle.haarAddCircle (T := (1 : ℝ)))] with y hy
    simp only [Finset.range_zero, Finset.sum_empty]
    exact hy
  | succ M ih =>
    have hadd : partialSumLp (M + 1) = partialSumLp M + stageFLp M := by
      unfold partialSumLp
      exact Finset.sum_range_succ stageFLp M
    rw [hadd]
    filter_upwards [Lp.coeFn_add (partialSumLp M) (stageFLp M), ih,
      (memLp_blockFun (stageBlockParams M)).coeFn_toLp] with y hy_add hy_ih hy_M
    simp only [Pi.add_apply] at hy_add
    change ⇑(stageFLp M) y = stageF M y at hy_M
    rw [hy_add, hy_ih, hy_M, Finset.sum_range_succ]

@[category API, AMS 42]
private lemma neg_one_le_re_finset_sum_stageF (s : Finset ℕ) (y : AddCircle (1 : ℝ)) :
    (-1 : ℝ) ≤ (∑ i ∈ s, stageF i y).re := by
  rw [Complex.re_sum]
  have hfloor : ∑ i ∈ s, -((1 / (stageT i : ℝ)) / 400) ≤ ∑ i ∈ s, (stageF i y).re :=
    Finset.sum_le_sum fun i _ => by
      simpa [stageF, blockFun, stageBlockParams, BlockParams.lam] using
        blockReal_lower_floor (stageBlockParams i) y
  have hsum_le : ∑ i ∈ s, (1 : ℝ) / (stageT i : ℝ) ≤ 1 :=
    le_trans (summable_inv_stageT.sum_le_tsum s (fun i _ => by positivity))
      tsum_inv_stageT_le_one
  have hrewrite : ∑ i ∈ s, -((1 / (stageT i : ℝ)) / 400) =
      -(1 / 400 : ℝ) * ∑ i ∈ s, (1 : ℝ) / (stageT i : ℝ) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    ring
  linarith

@[category API, AMS 42]
private lemma ae_lower_floor_base :
    ∀ᵐ y ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      (-1 : ℝ) ≤ (counterexampleF y).re ∧
        ∀ k : ℕ, (-1 : ℝ) ≤ (counterexampleF y - stageF k y).re := by
  have htend_Lp : Filter.Tendsto partialSumLp Filter.atTop (𝓝 counterexampleF) :=
    summable_stageFLp.hasSum.tendsto_sum_nat
  have htend_meas : MeasureTheory.TendstoInMeasure (AddCircle.haarAddCircle (T := (1 : ℝ)))
      (fun M => ⇑(partialSumLp M)) Filter.atTop ⇑counterexampleF :=
    MeasureTheory.tendstoInMeasure_of_tendsto_Lp htend_Lp
  obtain ⟨φ, hφ_mono, hφ_ae⟩ := htend_meas.exists_seq_tendsto_ae
  have hcoe_all : ∀ᵐ y ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      ∀ M : ℕ, ⇑(partialSumLp M) y = ∑ k ∈ Finset.range M, stageF k y :=
    MeasureTheory.ae_all_iff.mpr coeFn_partialSumLp_eq_ae
  filter_upwards [hφ_ae, hcoe_all] with y hy_lim hy_coe
  have hy_sum : Filter.Tendsto (fun m : ℕ => ∑ i ∈ Finset.range (φ m), stageF i y)
      Filter.atTop (𝓝 (counterexampleF y)) :=
    hy_lim.congr fun m => hy_coe (φ m)
  have hy_re : Filter.Tendsto (fun m : ℕ => (∑ i ∈ Finset.range (φ m), stageF i y).re)
      Filter.atTop (𝓝 (counterexampleF y).re) := by
    simpa [Function.comp_def] using Complex.continuous_re.continuousAt.tendsto.comp hy_sum
  refine ⟨ge_of_tendsto' hy_re (fun m => neg_one_le_re_finset_sum_stageF (Finset.range (φ m)) y),
    fun k => ?_⟩
  have hy_sub_re : Filter.Tendsto
      (fun m : ℕ => (∑ i ∈ Finset.range (φ m), stageF i y).re - (stageF k y).re)
      Filter.atTop (𝓝 ((counterexampleF y).re - (stageF k y).re)) :=
    hy_re.sub tendsto_const_nhds
  rw [Complex.sub_re]
  refine ge_of_tendsto hy_sub_re (Filter.eventually_atTop.mpr ⟨k + 1, fun m hm => ?_⟩)
  have hk_mem : k ∈ Finset.range (φ m) := by
    rw [Finset.mem_range]
    have hm_le : m ≤ φ m := hφ_mono.id_le m
    omega
  have herase : (∑ i ∈ Finset.range (φ m), stageF i y) - stageF k y =
      ∑ i ∈ (Finset.range (φ m)).erase k, stageF i y := by
    rw [← Finset.add_sum_erase _ _ hk_mem]
    ring
  have hre_eq : (∑ i ∈ Finset.range (φ m), stageF i y).re - (stageF k y).re =
      (∑ i ∈ (Finset.range (φ m)).erase k, stageF i y).re := by
    rw [← Complex.sub_re, herase]
  rw [hre_eq]
  exact neg_one_le_re_finset_sum_stageF ((Finset.range (φ m)).erase k) y

@[category API, AMS 42]
private lemma ae_lower_floor_dilations :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      ∀ j : ℕ, (-1 : ℝ) ≤ (counterexampleF (lacSeq j • x)).re ∧
        ∀ k : ℕ, (-1 : ℝ) ≤ (counterexampleF (lacSeq j • x) - stageF k (lacSeq j • x)).re :=
  ae_forall_nsmul_of_ae ae_lower_floor_base fun j =>
    lt_of_lt_of_le Nat.zero_lt_one (lacSeq_pos j)

/- ## 4. Almost-Everywhere Divergence and Disproof of Erdős Problem 996 -/

@[category API, AMS 42]
private lemma ae_not_tendsto_counterexampleF :
    ∀ᵐ x ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      ¬ Filter.Tendsto (fun N : ℕ => (∑ j ∈ Finset.range N, counterexampleF (lacSeq j • x)) / N)
        Filter.atTop (𝓝 (∫ t, counterexampleF t ∂(AddCircle.haarAddCircle (T := (1 : ℝ))))) := by
  filter_upwards [ae_lower_floor_dilations, ae_infinitely_many_good_stages] with x hfloor hgood
  rw [integral_counterexampleF_eq_zero]
  refine not_tendsto_zero_of_frequently_re_ge fun K => ?_
  obtain ⟨k, hkK, t, ht, h₀, hh₀, hhit⟩ := hgood K
  rw [Finset.mem_Ico] at hh₀
  refine ⟨stageNtrial k t, le_trans hkK (stageNtrial_ge_stage k t), ?_⟩
  refine avg_re_ge_hundred_of_good_trial k t
    (fun j => counterexampleF (lacSeq j • x))
    (fun r => stageF k (lacSeq (stagePtrial k t + r) • x))
    (fun j _ => (hfloor j).1)
    (fun r _ => (hfloor (stagePtrial k t + r)).2 k)
    (fun r hr => ?_)
  have hlac : lacSeq (stagePtrial k t + r) = 2 ^ (stageM k t + r * stageD_step k) := by
    unfold lacSeq
    rw [expSeq_trial_eq ht hr]
  rw [hlac]
  change (200 : ℝ) ≤
    blockReal (stageBlockParams k) ((2 ^ (stageM k t + r * (stageBlockParams k).D) : ℕ) • x)
  exact blockReal_ge_of_central_hit (stageBlockParams k) (stageEll_pos k t) hh₀.1 hh₀.2 hhit hr

end -- Main.lean

section
open MeasureTheory AddCircle Filter Topology Asymptotics Finset Real

/-- Does there exists a positive constant `C` such that for all `f ∈ L²[0,1]` and all lacunary
sequences `n`, if `‖f - fₖ‖₂ = O(1 / log log log k ^ C)`, then for almost every `x`,
`lim ∑ k ∈ Finset.range N, f (n k • x)) / N = ∫ t, f t ∂t`? -/
@[category research solved, question, AMS 42]
theorem erdos_996 :
    ¬ (∃ (C : ℝ), 0 < C ∧ ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
    (fun k => 1 / (log (log (log k))) ^ C)
    →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
    (𝓝 (∫ t, f t ∂haarAddCircle))) := by
  rintro ⟨C, hC, h⟩
  have hae_vol := h counterexampleF lacSeq isLacunary_lacSeq (counterexampleF_fourierTail_isBigO hC)
  have hae : ∀ᵐ x ∂(AddCircle.haarAddCircle (T := (1 : ℝ))),
      Filter.Tendsto (fun N : ℕ => (∑ k ∈ Finset.range N, counterexampleF (lacSeq k • x)) / N)
        Filter.atTop (𝓝 (∫ t, counterexampleF t ∂(AddCircle.haarAddCircle (T := (1 : ℝ))))) := by
    rwa [← haarAddCircle_one_eq_volume] at hae_vol
  have hfalse : ∀ᵐ (_ : AddCircle (1 : ℝ)) ∂(AddCircle.haarAddCircle (T := (1 : ℝ))), False := by
    filter_upwards [hae, ae_not_tendsto_counterexampleF] with x hx hnx
    exact hnx hx
  rw [MeasureTheory.ae_iff] at hfalse
  simp only [not_false_eq_true, Set.ofPred_true, measure_univ] at hfalse
  exact one_ne_zero hfalse

/-- The following theorem is proved in [Ma66]. -/
@[category research solved, AMS 42]
theorem erdos_996.variants.log2 : ∀ (C : ℝ), 0.5 < C →
    ∀ (f : Lp ℂ 2 (haarAddCircle (T := 1))) (n : ℕ → ℕ),
    IsLacunary n →
    (fun k => (eLpNorm (⇑f - fourierPartial f k) 2 (haarAddCircle (T := 1))).toReal) =O[atTop]
    (fun k => 1 / (log (log k)) ^ C)
    →
    ∀ᵐ x, Tendsto (fun N => (∑ k ∈ .range N, f (n k • x)) / N) atTop
    (𝓝 (∫ t, f t ∂haarAddCircle)) := by
  sorry

end

end Erdos996
