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
# Erdős Problem 859

*Reference:* [erdosproblems.com/859](https://www.erdosproblems.com/859)
-/

@[expose] public section

namespace Erdos859

/--
`DivisorSumSet t` is the set of natural numbers `n` such that `t` can be represented as
a sum of distinct divisors of `n`.
-/
def DivisorSumSet (t : ℕ) := { n : ℕ | ∃ s ⊆ Nat.divisors n, t = ∑ i ∈ s, i }

open Asymptotics Filter

/-- A weaker version of the problem proved by Erdos:
The density `dₜ` of `DivisorSumSet (t : ℕ)` is bounded from below by `1 / log (t) ^ c₃` and
from above by `1 / log (t) ^ c₄` for some positive constants `c₃` and `c₄`.
-/
@[category research solved, AMS 11]
theorem erdos_859.variants.erdos_upper_lower_bounds : ∃ᵉ (c₃ > (0 : ℝ)) (c₄ > (0 : ℝ)) (t₀ : ℕ),
    ∀ᶠ t in atTop, ∃ dₜ : ℝ, (DivisorSumSet t).HasDensity dₜ ∧
    1 / Real.log t ^ c₃ < dₜ ∧ dₜ < 1 / Real.log t ^ c₄ := by
  sorry


/-
**Erdős Problem 859**
The density `dₜ` of `DivisorSumSet (t : ℕ)` is asymptotically equivalent to ` c₁ / log (t) ^ c₂`
for some positive constants `c₁` and `c₂`.
-/
/-- The density of the divisor sum set is asymptotically equivalent to $c_1 / \log(t)^{c_2}$. -/
@[category research open, AMS 11]
theorem erdos_859 :
    ∃ c₁ > 0, ∃ c₂ > (0 : ℝ), ∃ d : ℕ → ℝ, (∀ t > 0, (DivisorSumSet t).HasDensity (d t)) ∧
      (fun (t : ℕ) ↦ d t) ~[atTop] (fun t ↦ c₁ / Real.log t ^ c₂) := by
  sorry

/--
A case where we can easily calculate the density of `DivisorSumSet t` is that of `t=0`.
-/
@[category textbook, AMS 11]
lemma erdos_859.variants.trivial_case : DivisorSumSet 0 = Set.univ := by
  simp [DivisorSumSet, Exists.intro ∅]

private lemma exists_subset_two_pow_sum (k : ℕ) :
    ∀ m < 2 ^ k, ∃ s ⊆ (Finset.range k).image (2 ^ ·), m = ∑ i ∈ s, i := by
  induction k with
  | zero =>
    intro m hm
    exact ⟨∅, by simp, by simp; omega⟩
  | succ k ih =>
    intro m hm
    have hsub : (Finset.range k).image (2 ^ ·) ⊆ (Finset.range (k + 1)).image (2 ^ ·) :=
      Finset.image_subset_image (Finset.range_mono k.le_succ)
    rcases lt_or_ge m (2 ^ k) with hlt | hge
    · obtain ⟨s, hs, rfl⟩ := ih m hlt
      exact ⟨s, hs.trans hsub, rfl⟩
    · obtain ⟨s, hs, hsum⟩ := ih (m - 2 ^ k) (by omega)
      have hnot : 2 ^ k ∉ s := fun hmem => by
        obtain ⟨j, hj, hjeq⟩ := Finset.mem_image.mp (hs hmem)
        exact (Finset.mem_range.mp hj).ne (Nat.pow_right_injective (by decide) hjeq)
      refine ⟨insert (2 ^ k) s, Finset.insert_subset
        (Finset.mem_image_of_mem _ (Finset.mem_range.mpr k.lt_succ_self)) (hs.trans hsub), ?_⟩
      rw [Finset.sum_insert hnot, ← hsum]
      omega

private lemma hasPosDensity_of_periodic_pos {S : Set ℕ} {M : ℕ} (hM : 0 < M)
    (h0_not : 0 ∉ S) (hM_mem : M ∈ S)
    (hper : ∀ {a b : ℕ}, 0 < b → a % M = b % M → a ∈ S → b ∈ S) : S.HasPosDensity := by
  classical
  let R : Finset ℕ := (Finset.range M).filter (fun r => r + M ∈ S)
  have h0R : 0 ∈ R := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hM, by simpa using hM_mem⟩
  have hR_pos : 0 < R.card := Finset.card_pos.mpr ⟨0, h0R⟩
  have hmem_iff : ∀ {n : ℕ}, 0 < n → (n ∈ S ↔ n % M ∈ R) := fun {n} hn => by
    rw [Finset.mem_filter, Finset.mem_range, and_iff_right (Nat.mod_lt n hM)]
    have hmod : (n % M + M) % M = n % M := by rw [Nat.add_mod_right, Nat.mod_mod]
    exact ⟨fun h => hper (by omega) hmod.symm h, fun h => hper hn hmod h⟩
  have hblock : ∀ q : ℕ, ((Finset.range (q * M)).filter (· % M ∈ R)).card = q * R.card := by
    intro q; induction q with
    | zero => simp
    | succ q ih =>
      have hdisj : Disjoint (Finset.range (q * M))
          (Finset.map (addLeftEmbedding (q * M)) (Finset.range M)) := by
        rw [Finset.disjoint_left]; intro x hx1 hx2
        obtain ⟨y, -, rfl⟩ := Finset.mem_map.mp hx2
        exact (Nat.le_add_right (q * M) y).not_gt (Finset.mem_range.mp hx1)
      rw [Nat.succ_mul, Finset.range_add, Finset.filter_union,
        Finset.card_union_of_disjoint (Finset.disjoint_filter_filter hdisj), ih,
        Finset.filter_map, Finset.card_map]
      have hfeq :
          (Finset.range M).filter ((fun x => x % M ∈ R) ∘ ⇑(addLeftEmbedding (q * M))) = R := by
        ext r; simp only [Finset.mem_filter, Finset.mem_range, Function.comp_apply,
          addLeftEmbedding_apply, R]
        refine and_congr_right fun hrM => ?_
        rw [mul_comm q M, Nat.mul_add_mod_self_left, Nat.mod_eq_of_lt hrM, and_iff_right hrM]
      rw [hfeq, Nat.succ_mul]
  refine ⟨(R.card : ℝ) / M, by positivity, ?_⟩
  rw [Set.HasDensity]
  have hlo : Tendsto (fun b : ℕ => (R.card : ℝ) / M - (R.card + 1 : ℝ) / b) atTop
      (nhds ((R.card : ℝ) / M)) := by
    simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (R.card + 1 : ℝ))
  have hhi : Tendsto (fun b : ℕ => (R.card : ℝ) / M + (R.card : ℝ) / b) atTop
      (nhds ((R.card : ℝ) / M)) := by
    simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat (R.card : ℝ))
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
    (eventually_ge_atTop 1 |>.mono fun b hb => ?_)
    (eventually_ge_atTop 1 |>.mono fun b hb => ?_)
  all_goals
    have hset : (S ∩ Set.univ) ∩ Set.Iio b = ↑(((Finset.range b).filter (· % M ∈ R)).erase 0) := by
      ext x; simp only [Set.mem_inter_iff, Set.mem_univ, and_true, Set.mem_Iio, Finset.mem_coe,
        Finset.mem_erase, Finset.mem_filter, Finset.mem_range]
      by_cases hx0 : x = 0
      · subst hx0; simp [h0_not]
      · simp [hx0, hmem_iff (Nat.pos_of_ne_zero hx0), and_comm]
    have h0_in : 0 ∈ (Finset.range b).filter (· % M ∈ R) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hb, by simpa using h0R⟩
    have hncard : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℕ) + 1 =
        ((Finset.range b).filter (· % M ∈ R)).card := by
      rw [hset, Set.ncard_coe_finset, Finset.card_erase_add_one h0_in]
    have hden_ncard : (Set.univ ∩ Set.Iio b).ncard = b := by simp
    let q := b / M
    have hqb_lo : q * M ≤ b := Nat.div_mul_le_self b M
    have hqb_hi : b < (q + 1) * M := by rw [mul_comm (q + 1) M]; exact Nat.lt_mul_div_succ b hM
    have hc_lo : q * R.card ≤ ((Finset.range b).filter (· % M ∈ R)).card := by
      rw [← hblock q]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hqb_lo))
    have hc_hi : ((Finset.range b).filter (· % M ∈ R)).card ≤ (q + 1) * R.card := by
      rw [← hblock (q + 1)]
      exact Finset.card_le_card (Finset.filter_subset_filter _ (Finset.range_mono hqb_hi.le))
    simp only [Set.partialDensity, hden_ncard]
    have hb_pos : (0 : ℝ) < b := Nat.cast_pos.mpr hb
    have hM_pos : (0 : ℝ) < M := Nat.cast_pos.mpr hM
  · rw [le_div_iff₀ hb_pos]
    have h1 : (b : ℝ) < ((q + 1 : ℝ) * M) := by exact_mod_cast hqb_hi
    have h2 : (q : ℝ) * R.card ≤ (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) + 1 := by
      exact_mod_cast (show q * R.card ≤ ((S ∩ Set.univ) ∩ Set.Iio b).ncard + 1 by omega)
    have h3 : (R.card : ℝ) * b ≤ (R.card : ℝ) * ((q + 1 : ℝ) * M) :=
      mul_le_mul_of_nonneg_left h1.le (Nat.cast_nonneg R.card)
    have h4 : (q : ℝ) * R.card * M ≤ ((((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) + 1) * M :=
      mul_le_mul_of_nonneg_right h2 hM_pos.le
    have hgoal_mul : ((R.card : ℝ) / M - (R.card + 1 : ℝ) / b) * b * M ≤
        (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) * M := by
      have hrew : ((R.card : ℝ) / M - (R.card + 1 : ℝ) / b) * b * M =
          (R.card : ℝ) * b - (R.card + 1 : ℝ) * M := by field_simp
      rw [hrew]; linarith
    exact le_of_mul_le_mul_right hgoal_mul hM_pos
  · rw [div_le_iff₀ hb_pos]
    have h1 : (q : ℝ) * M ≤ b := by exact_mod_cast hqb_lo
    have h2 : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) ≤ (q + 1 : ℝ) * R.card := by
      exact_mod_cast (show ((S ∩ Set.univ) ∩ Set.Iio b).ncard ≤ (q + 1) * R.card by omega)
    have h3 : (R.card : ℝ) * ((q : ℝ) * M) ≤ (R.card : ℝ) * b :=
      mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg R.card)
    have h4 : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) * M ≤ ((q + 1 : ℝ) * R.card) * M :=
      mul_le_mul_of_nonneg_right h2 hM_pos.le
    have hgoal_mul : (((S ∩ Set.univ) ∩ Set.Iio b).ncard : ℝ) * M ≤
        ((R.card : ℝ) / M + (R.card : ℝ) / b) * b * M := by
      have hrew : ((R.card : ℝ) / M + (R.card : ℝ) / b) * b * M =
          (R.card : ℝ) * b + (R.card : ℝ) * M := by field_simp
      rw [hrew]; linarith
    exact le_of_mul_le_mul_right hgoal_mul hM_pos

/--
An easy sanity check is to prove that for every natural number `t` the density `dₜ` is
a positive number.
Hint: investigate some multiplicative structure of `DivisorSumSet t`.
-/
@[category textbook, AMS 11]
lemma erdos_859.variants.positive_density (t : ℕ) :
    (DivisorSumSet t).HasPosDensity := by
  classical
  rcases eq_or_ne t 0 with rfl | ht0
  · rw [erdos_859.variants.trivial_case]
    exact ⟨1, one_pos, Set.HasDensity.univ⟩
  let M : ℕ := 2 ^ t * t.factorial
  have hM : 0 < M := Nat.mul_pos (pow_pos zero_lt_two t) t.factorial_pos
  refine hasPosDensity_of_periodic_pos hM ?_ ?_ ?_
  · rintro ⟨s, hs, hsum⟩
    rw [Nat.divisors_zero, Finset.subset_empty] at hs
    subst hs; simp [ht0] at hsum
  · obtain ⟨s, hs, hsum⟩ := exists_subset_two_pow_sum t t t.lt_two_pow_self
    refine ⟨s, fun x hx => ?_, hsum⟩
    obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp (hs hx)
    exact Nat.mem_divisors.mpr ⟨dvd_mul_of_dvd_left
      (Nat.pow_dvd_pow 2 (Finset.mem_range.mp hj).le) _, hM.ne'⟩
  · rintro a b hb hmod ⟨s, hs, rfl⟩
    refine ⟨s, fun i hi => ?_, rfl⟩
    have hi_dvd_a : i ∣ a := (Nat.mem_divisors.mp (hs hi)).1
    have hi_pos : 0 < i := Nat.pos_of_mem_divisors (hs hi)
    have hi_le : i ≤ ∑ j ∈ s, j :=
      Finset.single_le_sum (f := fun j => j) (fun _ _ => Nat.zero_le _) hi
    have hi_dvd_M : i ∣ M := dvd_mul_of_dvd_right (Nat.dvd_factorial hi_pos hi_le) _
    have hbm : b % i = 0 := by
      rw [← Nat.mod_mod_of_dvd b hi_dvd_M, ← hmod, Nat.mod_mod_of_dvd a hi_dvd_M]
      exact Nat.mod_eq_zero_of_dvd hi_dvd_a
    exact Nat.mem_divisors.mpr ⟨Nat.dvd_of_mod_eq_zero hbm, hb.ne'⟩

end Erdos859
