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
# Tripling until the seed's digits reappear

Starting with the least positive integer not used previously, repeatedly triple it and stop the
block at the first positive power whose decimal expansion contains the seed's digits. Then repeat
from the new least missing positive integer.

*References:*
- [A331631](https://oeis.org/A331631)
-/

@[expose] public section

namespace OeisA331631

/-- The decimal digits of `seed` occur contiguously in the decimal digits of `value`. -/
def ContainsSeed (seed value : ℕ) : Prop :=
  (Nat.digits 10 seed).IsInfix (Nat.digits 10 value)

@[category test, AMS 11]
theorem contains_seed_12_5123 : ContainsSeed 12 5123 := by
  norm_num [ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
    Nat.digits_of_two_le_of_pos]

@[category test, AMS 11]
theorem not_contains_seed_12_5213 : ¬ContainsSeed 12 5213 := by
  norm_num [ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
    Nat.digits_of_two_le_of_pos]
  decide

/-- `exponent` is the first positive tripling exponent whose value contains the seed. -/
def StopsAt (seed exponent : ℕ) : Prop :=
  0 < exponent ∧
    ContainsSeed seed (seed * 3 ^ exponent) ∧
    ∀ j, 0 < j → j < exponent → ¬ContainsSeed seed (seed * 3 ^ j)

@[category test, AMS 11]
theorem not_stops_at_1_0 : ¬StopsAt 1 0 := by
  simp [StopsAt]

/-- The complete block through its first successful positive tripling exponent. -/
def blockValues (seed exponent : ℕ) : List ℕ :=
  (List.range (exponent + 1)).map fun j ↦ seed * 3 ^ j

/-- A block includes its seed and every product through the stopping exponent. -/
@[category API, AMS 11]
theorem block_values_length (seed exponent : ℕ) :
    (blockValues seed exponent).length = exponent + 1 := by
  simp [blockValues]

/-- `value` is positive and has not occurred before index `start`. -/
def MissingBefore (a : ℕ → ℕ) (start value : ℕ) : Prop :=
  0 < value ∧ ∀ i < start, a i ≠ value

/-- `seed` is the least positive value missing before a block boundary. -/
def LeastMissingBefore (a : ℕ → ℕ) (start seed : ℕ) : Prop :=
  MissingBefore a start seed ∧
    ∀ value, MissingBefore a start value → seed ≤ value

/--
A total sequence follows the construction when explicit consecutive block boundaries and finite
first-stopping exponents witness every block.
-/
def FollowsRule (a : ℕ → ℕ) : Prop :=
  ∃ boundary stop : ℕ → ℕ,
    boundary 0 = 0 ∧
    ∀ blockIndex,
      let start := boundary blockIndex
      let seed := a start
      LeastMissingBefore a start seed ∧
        StopsAt seed (stop blockIndex) ∧
        (∀ j ≤ stop blockIndex, a (start + j) = seed * 3 ^ j) ∧
        boundary (blockIndex + 1) = start + stop blockIndex + 1

/-- `seed` is the least positive value absent from the finite history. -/
def LeastMissing (history : List ℕ) (seed : ℕ) : Prop :=
  0 < seed ∧ seed ∉ history ∧
    ∀ smaller ∈ Finset.Ico 1 seed, smaller ∈ history

/-- A finite history made by appending complete source-valid blocks. -/
inductive ValidBlockPrefix : List ℕ → Prop
  | nil : ValidBlockPrefix []
  | append {history : List ℕ} {seed exponent : ℕ}
      (valid : ValidBlockPrefix history)
      (least : LeastMissing history seed)
      (stops : StopsAt seed exponent) :
      ValidBlockPrefix (history ++ blockValues seed exponent)

/--
A value occurs at the official OEIS index $n\geq 1$ in a finite valid prefix.
The total sequences in `FollowsRule` use index $n-1$ for the same term.
-/
def TermAt (n value : ℕ) : Prop :=
  0 < n ∧ ∃ xs, ValidBlockPrefix xs ∧ xs[n - 1]? = some value

/-- Index zero is outside the official OEIS domain. -/
@[category test, AMS 11]
theorem not_term_at_zero (value : ℕ) : ¬TermAt 0 value := by
  simp [TermAt]

private def initialBlocks : List ℕ :=
  [1, 3, 9, 27, 81, 2, 6, 18, 54, 162, 4, 12, 36, 108, 324, 5, 15]

@[category API, AMS 11]
private theorem initialBlocks_valid : ValidBlockPrefix initialBlocks := by
  have h0 : ValidBlockPrefix [] := ValidBlockPrefix.nil
  have h1 : ValidBlockPrefix [1, 3, 9, 27, 81] := by
    have hblock : blockValues 1 4 = [1, 3, 9, 27, 81] := by decide
    simpa only [hblock, List.nil_append] using
      ValidBlockPrefix.append (seed := 1) (exponent := 4) h0
        (by norm_num [LeastMissing]) (by
          norm_num [StopsAt, ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
            Nat.digits_of_two_le_of_pos]
          intro j hj hlt
          interval_cases j <;>
            norm_num [ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
              Nat.digits_of_two_le_of_pos])
  have h2 : ValidBlockPrefix [1, 3, 9, 27, 81, 2, 6, 18, 54, 162] := by
    have hblock : blockValues 2 4 = [2, 6, 18, 54, 162] := by decide
    simpa only [hblock, List.cons_append, List.nil_append] using
      ValidBlockPrefix.append (seed := 2) (exponent := 4) h1
        (by
          norm_num [LeastMissing])
        (by
          norm_num [StopsAt, ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
            Nat.digits_of_two_le_of_pos]
          intro j hj hlt
          interval_cases j <;>
            norm_num [ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
              Nat.digits_of_two_le_of_pos])
  have h3 : ValidBlockPrefix [1, 3, 9, 27, 81, 2, 6, 18, 54, 162, 4, 12, 36, 108, 324] := by
    have hblock : blockValues 4 4 = [4, 12, 36, 108, 324] := by decide
    simpa only [hblock, List.cons_append, List.nil_append] using
      ValidBlockPrefix.append (seed := 4) (exponent := 4) h2
        (by
          norm_num [LeastMissing]
          intro smaller hsmall hlt
          interval_cases smaller <;> norm_num)
        (by
          norm_num [StopsAt, ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
            Nat.digits_of_two_le_of_pos]
          intro j hj hlt
          interval_cases j <;>
            norm_num [ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
              Nat.digits_of_two_le_of_pos])
  have h4 : ValidBlockPrefix initialBlocks := by
    have hblock : blockValues 5 1 = [5, 15] := by decide
    simpa only [initialBlocks, hblock, List.cons_append, List.nil_append] using
      ValidBlockPrefix.append (seed := 5) (exponent := 1) h3
        (by
          norm_num [LeastMissing]
          intro smaller hsmall hlt
          interval_cases smaller <;> norm_num)
        (by
          norm_num [StopsAt, ContainsSeed, List.infix_cons_iff, List.prefix_cons_iff,
            Nat.digits_of_two_le_of_pos]
          intro j hj hzero
          omega)
  exact h4

@[category test, AMS 11]
theorem a_1 : TermAt 1 1 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_2 : TermAt 2 3 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_3 : TermAt 3 9 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_4 : TermAt 4 27 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_5 : TermAt 5 81 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_6 : TermAt 6 2 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_7 : TermAt 7 6 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_8 : TermAt 8 18 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_9 : TermAt 9 54 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_10 : TermAt 10 162 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_11 : TermAt 11 4 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_12 : TermAt 12 12 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_13 : TermAt 13 36 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_14 : TermAt 14 108 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_15 : TermAt 15 324 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_16 : TermAt 16 5 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

@[category test, AMS 11]
theorem a_17 : TermAt 17 15 := by
  exact ⟨by decide, initialBlocks, initialBlocks_valid, by decide⟩

/-! ## Proof of the conjecture -/

namespace Proof

/-! ### Step 1: Digit suffix lemma -/

@[category API, AMS 11]
private lemma digits_add_mul_ten_pow (s : ℕ) (hs : 0 < s) :
    ∀ (k r : ℕ), r < 10 ^ k →
      ∃ L : List ℕ, Nat.digits 10 (r + 10 ^ k * s) = L ++ Nat.digits 10 s
  | 0, r, hr => by
      have hr0 : r = 0 := by simpa using hr
      subst hr0
      exact ⟨[], by simp⟩
  | k + 1, r, hr => by
      have hpos : 0 < r + 10 ^ (k + 1) * s := by positivity
      have hdiv : (r + 10 ^ (k + 1) * s) / 10 = r / 10 + 10 ^ k * s := by
        have : 10 ^ (k + 1) * s = (10 ^ k * s) * 10 := by ring
        rw [this, Nat.add_mul_div_right _ _ (by decide : 0 < 10)]
      have hr' : r / 10 < 10 ^ k := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
        simpa [pow_succ] using hr
      obtain ⟨L, hL⟩ := digits_add_mul_ten_pow s hs k (r / 10) hr'
      refine ⟨((r + 10 ^ (k + 1) * s) % 10) :: L, ?_⟩
      rw [Nat.digits_def' (by decide : 1 < 10) hpos, hdiv, hL, List.cons_append]

@[category API, AMS 11]
private lemma containsSeed_of_bounds {s v k : ℕ} (hs : 0 < s)
    (hlo : s * 10 ^ k ≤ v) (hhi : v < (s + 1) * 10 ^ k) :
    ContainsSeed s v := by
  have hv : v = (v - s * 10 ^ k) + 10 ^ k * s := by
    have : s * 10 ^ k = 10 ^ k * s := mul_comm _ _
    omega
  have hr : v - s * 10 ^ k < 10 ^ k := by
    have : (s + 1) * 10 ^ k = s * 10 ^ k + 10 ^ k := by ring
    omega
  obtain ⟨L, hL⟩ := digits_add_mul_ten_pow s hs k (v - s * 10 ^ k) hr
  rw [ContainsSeed, hv, hL]
  exact ⟨L, [], by simp⟩

/-! ### Step 2: Irrationality of `log 3 / log 10` and positive fractional-part density -/

@[category API, AMS 11]
private lemma log_three_div_log_ten_ne_rat (p : ℤ) (q : ℕ) (hq : 0 < q) :
    Real.log 3 / Real.log 10 ≠ (p : ℝ) / (q : ℝ) := by
  intro h
  have hlog3 : 0 < Real.log 3 := Real.log_pos (by norm_num)
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have hqR : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hmul : (q : ℝ) * Real.log 3 = (p : ℝ) * Real.log 10 := by
    have := (div_eq_div_iff hlog10.ne' hqR.ne').mp h
    linarith
  have hp_pos : (0 : ℝ) < p := by
    have : (0 : ℝ) < (p : ℝ) * Real.log 10 := by linarith [mul_pos hqR hlog3]
    exact (mul_pos_iff_of_pos_right hlog10).mp this
  have hpZ : 0 < p := Int.cast_pos.mp hp_pos
  obtain ⟨a, ha⟩ : ∃ a : ℕ, p = (a : ℤ) := ⟨p.toNat, (Int.toNat_of_nonneg hpZ.le).symm⟩
  have ha_pos : 0 < a := by omega
  have hlog_eq : Real.log ((3 : ℝ) ^ q) = Real.log ((10 : ℝ) ^ a) := by
    rw [Real.log_pow, Real.log_pow, hmul, ha]
    push_cast
    ring
  have hpowR : (3 : ℝ) ^ q = (10 : ℝ) ^ a := by
    have h1 : (0 : ℝ) < (3 : ℝ) ^ q := by positivity
    have h2 : (0 : ℝ) < (10 : ℝ) ^ a := by positivity
    exact Real.log_injOn_pos h1 h2 hlog_eq
  have hpowN : 3 ^ q = 10 ^ a := by exact_mod_cast hpowR
  have h2dvd : 2 ∣ 10 ^ a := dvd_pow (by decide : 2 ∣ 10) ha_pos.ne'
  rw [← hpowN] at h2dvd
  have h2_3 : 2 ∣ 3 := Nat.Prime.dvd_of_dvd_pow Nat.prime_two h2dvd
  norm_num at h2_3

/-- Pigeonhole principle: for `α = log 3 / log 10` and any `ε > 0`, there exist `e ≥ 1` and
`k : ℕ` such that `0 < e * α - k < ε`. -/
@[category API, AMS 11]
private lemma exists_small_pos_fract (ε : ℝ) (hε : 0 < ε) :
    ∃ (e : ℕ) (k : ℕ), 0 < e ∧ 0 < (e : ℝ) * (Real.log 3 / Real.log 10) - (k : ℝ) ∧
      (e : ℝ) * (Real.log 3 / Real.log 10) - (k : ℝ) < ε := by
  set α : ℝ := Real.log 3 / Real.log 10 with hα_def
  have hα_pos : 0 < α := div_pos (Real.log_pos (by norm_num)) (Real.log_pos (by norm_num))
  set δ₀ : ℝ := min ε (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min hε (by norm_num)
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / δ₀)
  have hM_pos : 0 < M := by
    by_contra h0
    have : M = 0 := by omega
    subst this
    have : 0 < 1 / δ₀ := div_pos one_pos hδ₀
    linarith
  have hM_inv : 1 / (M : ℝ) < δ₀ := by
    have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
    rw [div_lt_iff₀ hMR]
    have := (div_lt_iff₀ hδ₀).mp hM
    linarith
  let bucket : Fin (M + 1) → Fin M := fun i =>
    ⟨Nat.floor ((M : ℝ) * Int.fract ((i.val : ℝ) * α)), by
      have hfr : Int.fract ((i.val : ℝ) * α) < 1 := Int.fract_lt_one _
      have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      have hlt : (M : ℝ) * Int.fract ((i.val : ℝ) * α) < (M : ℝ) := by nlinarith
      exact (Nat.floor_lt (by positivity)).mpr hlt⟩
  have hnotinj : ¬ Function.Injective bucket := by
    intro hinj
    have := Fintype.card_le_of_injective bucket hinj
    simp at this
  rw [Function.Injective] at hnotinj
  push Not at hnotinj
  obtain ⟨i, j, hbij, hij⟩ := hnotinj
  have hex_diff : ∃ d : ℕ, ∃ m : ℤ, 0 < d ∧
      |(d : ℝ) * α - (m : ℝ)| < 1 / (M : ℝ) := by
    have hdist : ∀ a b : Fin (M + 1), a.val < b.val → bucket a = bucket b →
        ∃ d : ℕ, ∃ m : ℤ, 0 < d ∧ |(d : ℝ) * α - (m : ℝ)| < 1 / (M : ℝ) := by
      intro a b hab hbeq
      have hfl_eq : Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * α)) =
          Nat.floor ((M : ℝ) * Int.fract ((b.val : ℝ) * α)) := congrArg Fin.val hbeq
      set N := Nat.floor ((M : ℝ) * Int.fract ((a.val : ℝ) * α))
      have ha1 : (N : ℝ) ≤ (M : ℝ) * Int.fract ((a.val : ℝ) * α) :=
        Nat.floor_le (by positivity)
      have ha2 : (M : ℝ) * Int.fract ((a.val : ℝ) * α) < (N : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have hb1 : (N : ℝ) ≤ (M : ℝ) * Int.fract ((b.val : ℝ) * α) := by
        rw [hfl_eq]; exact Nat.floor_le (by positivity)
      have hb2 : (M : ℝ) * Int.fract ((b.val : ℝ) * α) < (N : ℝ) + 1 := by
        rw [hfl_eq]; exact Nat.lt_floor_add_one _
      have hMR : (0 : ℝ) < M := Nat.cast_pos.mpr hM_pos
      have hdiff_lt : |Int.fract ((b.val : ℝ) * α) - Int.fract ((a.val : ℝ) * α)| <
          1 / (M : ℝ) := by
        rw [abs_lt]
        constructor
        · have h1 : (M : ℝ) * (Int.fract ((a.val : ℝ) * α) - Int.fract ((b.val : ℝ) * α)) < 1 := by
            linarith
          have h2 : Int.fract ((a.val : ℝ) * α) - Int.fract ((b.val : ℝ) * α) < 1 / (M : ℝ) :=
            (lt_div_iff₀' hMR).mpr h1
          linarith
        · have h1 : (M : ℝ) * (Int.fract ((b.val : ℝ) * α) - Int.fract ((a.val : ℝ) * α)) < 1 := by
            linarith
          exact (lt_div_iff₀' hMR).mpr h1
      refine ⟨b.val - a.val, ⌊(b.val : ℝ) * α⌋ - ⌊(a.val : ℝ) * α⌋, by omega, ?_⟩
      have hcast : ((b.val - a.val : ℕ) : ℝ) = (b.val : ℝ) - (a.val : ℝ) :=
        Nat.cast_sub hab.le
      have heq : ((b.val - a.val : ℕ) : ℝ) * α -
          ((⌊(b.val : ℝ) * α⌋ - ⌊(a.val : ℝ) * α⌋ : ℤ) : ℝ) =
          Int.fract ((b.val : ℝ) * α) - Int.fract ((a.val : ℝ) * α) := by
        rw [hcast, Int.cast_sub, Int.fract, Int.fract]
        ring
      rw [heq]
      exact hdiff_lt
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hij) with hlt | hgt
    · exact hdist i j hlt hbij
    · exact hdist j i hgt hbij.symm
  obtain ⟨d, m, hd_pos, hdm⟩ := hex_diff
  have hne0 : (d : ℝ) * α - (m : ℝ) ≠ 0 := by
    intro h0
    have : α = (m : ℝ) / (d : ℝ) := by
      have hdR : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
      rw [eq_div_iff hdR.ne']
      linarith
    exact log_three_div_log_ten_ne_rat m d hd_pos this
  have hdm_lt : |(d : ℝ) * α - (m : ℝ)| < δ₀ := hdm.trans hM_inv
  have hδ₀_le_ε : δ₀ ≤ ε := min_le_left _ _
  have hδ₀_le_half : δ₀ ≤ 1 / 2 := min_le_right _ _
  have mk_nat : ∀ (e : ℕ) (kZ : ℤ), 0 < e → 0 < (e : ℝ) * α - (kZ : ℝ) →
      (e : ℝ) * α - (kZ : ℝ) < ε →
      (e : ℝ) * α - (kZ : ℝ) < 1 →
      ∃ (e' : ℕ) (k : ℕ), 0 < e' ∧ 0 < (e' : ℝ) * α - (k : ℝ) ∧
        (e' : ℝ) * α - (k : ℝ) < ε := by
    intro e kZ he hpos hltε hlt1
    have hkZ_gt : ((-1 : ℤ) : ℝ) < (kZ : ℝ) := by
      have : (0 : ℝ) < (e : ℝ) * α := mul_pos (Nat.cast_pos.mpr he) hα_pos
      push_cast
      linarith
    have hkZ_nn : 0 ≤ kZ := by
      have : (-1 : ℤ) < kZ := Int.cast_lt.mp hkZ_gt
      omega
    have hkcast : ((kZ.toNat : ℕ) : ℝ) = (kZ : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hkZ_nn
    refine ⟨e, kZ.toNat, he, ?_, ?_⟩
    · rwa [hkcast]
    · rwa [hkcast]
  rcases lt_or_gt_of_ne hne0 with hneg | hpos
  · set Δ : ℝ := (m : ℝ) - (d : ℝ) * α
    have hΔ_pos : 0 < Δ := by linarith
    have hΔ_lt : Δ < δ₀ := by
      have : |(d : ℝ) * α - (m : ℝ)| = Δ := by rw [abs_of_neg hneg]; ring
      linarith
    set r : ℕ := Nat.floor (1 / Δ)
    have hr_pos : 0 < r := by
      have hge2 : (2 : ℝ) ≤ 1 / Δ := by
        rw [le_div_iff₀ hΔ_pos]
        linarith
      have : 1 ≤ r := Nat.le_floor (by linarith)
      omega
    have hr_le : (r : ℝ) * Δ ≤ 1 := by
      have := Nat.floor_le (show 0 ≤ 1 / Δ by positivity)
      exact (le_div_iff₀ hΔ_pos).mp this
    have hr_lt_strict : (r : ℝ) * Δ < 1 := by
      rcases lt_or_eq_of_le hr_le with hlt | heq
      · exact hlt
      · exfalso
        have hrd : 0 < r * d := Nat.mul_pos hr_pos hd_pos
        have hrdR : (0 : ℝ) < ((r * d : ℕ) : ℝ) := Nat.cast_pos.mpr hrd
        have hrat : α = ((r * m - 1 : ℤ) : ℝ) / ((r * d : ℕ) : ℝ) := by
          rw [eq_div_iff hrdR.ne']
          push_cast
          have : (r : ℝ) * ((m : ℝ) - (d : ℝ) * α) = 1 := heq
          linarith
        exact log_three_div_log_ten_ne_rat (r * m - 1) (r * d) hrd hrat
    have hr_gt : 1 < ((r : ℝ) + 1) * Δ := by
      have := Nat.lt_floor_add_one (1 / Δ)
      exact (div_lt_iff₀ hΔ_pos).mp this
    have hid : ((r * d : ℕ) : ℝ) * α - ((r * m - 1 : ℤ) : ℝ) = 1 - (r : ℝ) * Δ := by
      push_cast
      have : Δ = (m : ℝ) - (d : ℝ) * α := rfl
      linarith
    exact mk_nat (r * d) (r * m - 1) (Nat.mul_pos hr_pos hd_pos)
      (by linarith) (by linarith) (by linarith)
  · have hlt : (d : ℝ) * α - (m : ℝ) < δ₀ := by
      rwa [abs_of_pos hpos] at hdm_lt
    exact mk_nat d m hd_pos hpos (by linarith) (by linarith)

/-! ### Step 3: Every positive seed has a stopping exponent -/

@[category API, AMS 11]
private lemma exists_containsSeed_tripling (s : ℕ) (hs : 0 < s) :
    ∃ e : ℕ, 0 < e ∧ ContainsSeed s (s * 3 ^ e) := by
  have hsR : (0 : ℝ) < s := Nat.cast_pos.mpr hs
  have hlog10 : 0 < Real.log 10 := Real.log_pos (by norm_num)
  have h1s : (1 : ℝ) < 1 + 1 / (s : ℝ) := by
    have : (0 : ℝ) < 1 / (s : ℝ) := div_pos one_pos hsR
    linarith
  have hε : 0 < Real.log (1 + 1 / (s : ℝ)) / Real.log 10 :=
    div_pos (Real.log_pos h1s) hlog10
  obtain ⟨e, k, he_pos, hlo, hhi⟩ := exists_small_pos_fract _ hε
  have hlo' : (k : ℝ) * Real.log 10 < (e : ℝ) * Real.log 3 := by
    have : (0 : ℝ) < ((e : ℝ) * (Real.log 3 / Real.log 10) - (k : ℝ)) * Real.log 10 :=
      mul_pos hlo hlog10
    have hsimp : ((e : ℝ) * (Real.log 3 / Real.log 10) - (k : ℝ)) * Real.log 10 =
        (e : ℝ) * Real.log 3 - (k : ℝ) * Real.log 10 := by
      field_simp [hlog10.ne']
    linarith
  have hhi' : (e : ℝ) * Real.log 3 < (k : ℝ) * Real.log 10 + Real.log (1 + 1 / (s : ℝ)) := by
    have hmul := mul_lt_mul_of_pos_right hhi hlog10
    have hsimp1 : ((e : ℝ) * (Real.log 3 / Real.log 10) - (k : ℝ)) * Real.log 10 =
        (e : ℝ) * Real.log 3 - (k : ℝ) * Real.log 10 := by
      field_simp [hlog10.ne']
    have hsimp2 : Real.log (1 + 1 / (s : ℝ)) / Real.log 10 * Real.log 10 =
        Real.log (1 + 1 / (s : ℝ)) := div_mul_cancel₀ _ hlog10.ne'
    linarith
  have hexp_lo : (10 : ℝ) ^ k < (3 : ℝ) ^ e := by
    have h1 : Real.log ((10 : ℝ) ^ k) < Real.log ((3 : ℝ) ^ e) := by
      rw [Real.log_pow, Real.log_pow]; exact hlo'
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
  have hexp_hi : (3 : ℝ) ^ e < (10 : ℝ) ^ k * (1 + 1 / (s : ℝ)) := by
    have h1 : Real.log ((3 : ℝ) ^ e) < Real.log ((10 : ℝ) ^ k * (1 + 1 / (s : ℝ))) := by
      rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow]
      exact hhi'
    have := Real.exp_lt_exp.mpr h1
    rwa [Real.exp_log (by positivity), Real.exp_log (by positivity)] at this
  have hlo_mul : (s : ℝ) * (10 : ℝ) ^ k < (s : ℝ) * (3 : ℝ) ^ e :=
    mul_lt_mul_of_pos_left hexp_lo hsR
  have hhi_mul : (s : ℝ) * (3 : ℝ) ^ e < ((s : ℝ) + 1) * (10 : ℝ) ^ k := by
    have h1 := mul_lt_mul_of_pos_left hexp_hi hsR
    have h2 : (s : ℝ) * ((10 : ℝ) ^ k * (1 + 1 / (s : ℝ))) = ((s : ℝ) + 1) * (10 : ℝ) ^ k := by
      field_simp [hsR.ne']
    linarith
  have hloN : s * 10 ^ k ≤ s * 3 ^ e := by
    have : s * 10 ^ k < s * 3 ^ e := by exact_mod_cast hlo_mul
    exact this.le
  have hhiN : s * 3 ^ e < (s + 1) * 10 ^ k := by
    exact_mod_cast hhi_mul
  exact ⟨e, he_pos, containsSeed_of_bounds hs hloN hhiN⟩

open Classical in
private noncomputable def stopExp (s : ℕ) : ℕ :=
  if hs : 0 < s then Nat.find (exists_containsSeed_tripling s hs) else 1

open Classical in
@[category API, AMS 11]
private lemma stopsAt_stopExp {s : ℕ} (hs : 0 < s) : StopsAt s (stopExp s) := by
  have hex := exists_containsSeed_tripling s hs
  have hspec := Nat.find_spec hex
  have hdef : stopExp s = Nat.find hex := dif_pos hs
  rw [hdef]
  refine ⟨hspec.1, hspec.2, fun j hj hlt => ?_⟩
  have hnot := Nat.find_min hex hlt
  intro hc
  exact hnot ⟨hj, hc⟩

/-! ### Step 4: Recursive block construction -/

@[category API, AMS 11]
private lemma exists_missing_pos (L : List ℕ) : ∃ m : ℕ, 0 < m ∧ m ∉ L := by
  refine ⟨L.sum + 1, Nat.succ_pos _, ?_⟩
  intro hmem
  have hle : L.sum + 1 ≤ L.sum := List.le_sum_of_mem hmem
  omega

private noncomputable def leastMissingList (L : List ℕ) : ℕ :=
  Nat.find (exists_missing_pos L)

@[category API, AMS 11]
private lemma leastMissingList_pos (L : List ℕ) : 0 < leastMissingList L :=
  (Nat.find_spec (exists_missing_pos L)).1

@[category API, AMS 11]
private lemma leastMissingList_not_mem (L : List ℕ) : leastMissingList L ∉ L :=
  (Nat.find_spec (exists_missing_pos L)).2

@[category API, AMS 11]
private lemma leastMissingList_le {L : List ℕ} {m : ℕ} (hm : 0 < m) (hnot : m ∉ L) :
    leastMissingList L ≤ m :=
  Nat.find_min' (exists_missing_pos L) ⟨hm, hnot⟩

private noncomputable def prefixList : ℕ → List ℕ
  | 0 => []
  | b + 1 =>
      let prev := prefixList b
      let s := leastMissingList prev
      prev ++ blockValues s (stopExp s)

private noncomputable def bSeed (b : ℕ) : ℕ := leastMissingList (prefixList b)
private noncomputable def bStop (b : ℕ) : ℕ := stopExp (bSeed b)
private noncomputable def bBoundary (b : ℕ) : ℕ := (prefixList b).length

@[category API, AMS 11]
private lemma bSeed_pos (b : ℕ) : 0 < bSeed b := leastMissingList_pos _

@[category API, AMS 11]
private lemma bBoundary_zero : bBoundary 0 = 0 := rfl

@[category API, AMS 11]
private lemma bBoundary_succ (b : ℕ) :
    bBoundary (b + 1) = bBoundary b + bStop b + 1 := by
  simp only [bBoundary, prefixList, List.length_append, block_values_length, bSeed, bStop]
  omega

@[category API, AMS 11]
private lemma bBoundary_strictMono : StrictMono bBoundary := by
  apply strictMono_nat_of_lt_succ
  intro b
  rw [bBoundary_succ]
  omega

@[category API, AMS 11]
private lemma le_bBoundary (b : ℕ) : b ≤ bBoundary b := by
  induction b with
  | zero => simp [bBoundary]
  | succ b ih =>
      rw [bBoundary_succ]
      omega

@[category API, AMS 11]
private lemma prefixList_getElem_of_le {b₁ b₂ : ℕ} (h : b₁ ≤ b₂) {i : ℕ}
    (hi : i < (prefixList b₁).length) :
    (prefixList b₂)[i]'(lt_of_lt_of_le hi (bBoundary_strictMono.monotone h)) =
      (prefixList b₁)[i]'hi := by
  induction h with
  | refl => rfl
  | @step m hbm ih =>
      simp only [prefixList]
      rw [List.getElem_append_left (lt_of_lt_of_le hi (bBoundary_strictMono.monotone hbm))]
      exact ih

/-- The constructed sequence `a : ℕ → ℕ`. -/
private noncomputable def seq (n : ℕ) : ℕ :=
  (prefixList (n + 1))[n]'(by have := le_bBoundary (n + 1); unfold bBoundary at this; omega)

@[category API, AMS 11]
private lemma seq_eq_prefixList_getElem {b i : ℕ} (hi : i < bBoundary b) :
    seq i = (prefixList b)[i]'hi := by
  unfold seq
  rcases le_or_gt (i + 1) b with hle | hgt
  · exact (prefixList_getElem_of_le hle (by have := le_bBoundary (i + 1); unfold bBoundary at this; omega)).symm
  · exact prefixList_getElem_of_le hgt.le hi

@[category API, AMS 11]
private lemma seq_at_block (b j : ℕ) (hj : j ≤ bStop b) :
    seq (bBoundary b + j) = bSeed b * 3 ^ j := by
  have hlt : bBoundary b + j < bBoundary (b + 1) := by
    rw [bBoundary_succ]; omega
  rw [seq_eq_prefixList_getElem hlt]
  simp only [prefixList]
  have hge : (prefixList b).length ≤ bBoundary b + j := by
    unfold bBoundary; omega
  rw [List.getElem_append_right hge]
  have hsub : bBoundary b + j - (prefixList b).length = j := by
    unfold bBoundary; omega
  simp only [blockValues, List.getElem_map, List.getElem_range, hsub, bSeed]

@[category API, AMS 11]
private lemma mem_prefixList_iff {b v : ℕ} :
    v ∈ prefixList b ↔ ∃ i < bBoundary b, seq i = v := by
  constructor
  · intro hmem
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hmem
    exact ⟨i, hi, seq_eq_prefixList_getElem hi⟩
  · rintro ⟨i, hi, rfl⟩
    rw [seq_eq_prefixList_getElem hi]
    exact List.getElem_mem hi

@[category API, AMS 11]
private lemma seq_followsRule : FollowsRule seq := by
  refine ⟨bBoundary, bStop, bBoundary_zero, fun b => ?_⟩
  have hseed : seq (bBoundary b) = bSeed b := by
    have := seq_at_block b 0 (Nat.zero_le _)
    simpa using this
  dsimp only
  rw [hseed]
  refine ⟨?_, stopsAt_stopExp (bSeed_pos b), fun j hj => seq_at_block b j hj, bBoundary_succ b⟩
  refine ⟨⟨bSeed_pos b, ?_⟩, ?_⟩
  · intro i hi heq
    exact leastMissingList_not_mem (prefixList b) (mem_prefixList_iff.mpr ⟨i, hi, heq⟩)
  · intro v ⟨hv_pos, hv_not⟩
    apply leastMissingList_le hv_pos
    intro hmem
    obtain ⟨i, hi, heq⟩ := mem_prefixList_iff.mp hmem
    exact hv_not i hi heq

/-! ### Step 5: Block decomposition, injectivity, and surjectivity -/

@[category API, AMS 11]
private lemma exists_block_of_nat (n : ℕ) :
    ∃ b j : ℕ, j ≤ bStop b ∧ n = bBoundary b + j := by
  have hex : ∃ b : ℕ, n < bBoundary (b + 1) :=
    ⟨n, by have := le_bBoundary (n + 1); omega⟩
  set b := Nat.find hex with hb_def
  have hlt : n < bBoundary (b + 1) := Nat.find_spec hex
  have hle : bBoundary b ≤ n := by
    cases hb : b with
    | zero => simp [bBoundary, prefixList]
    | succ b' =>
        have hnot : ¬ (n < bBoundary (b' + 1)) :=
          Nat.find_min hex (show b' < Nat.find hex by omega)
        omega
  refine ⟨b, n - bBoundary b, ?_, by omega⟩
  have := bBoundary_succ b
  omega

@[category API, AMS 11]
private lemma seq_injective : Function.Injective seq := by
  intro i₁ i₂ heq
  obtain ⟨b₁, j₁, hj₁, rfl⟩ := exists_block_of_nat i₁
  obtain ⟨b₂, j₂, hj₂, rfl⟩ := exists_block_of_nat i₂
  rw [seq_at_block b₁ j₁ hj₁, seq_at_block b₂ j₂ hj₂] at heq
  have hlt_case : ∀ {a b ja jb : ℕ}, a < b → ja ≤ bStop a → jb ≤ bStop b →
      bSeed a * 3 ^ ja ≠ bSeed b * 3 ^ jb := by
    intro a b ja jb hab hja hjb hmul
    rcases le_or_gt jb ja with hle | hgt
    · have hpow : 3 ^ ja = 3 ^ (ja - jb) * 3 ^ jb := by
        rw [← pow_add, Nat.sub_add_cancel hle]
      rw [hpow, ← mul_assoc] at hmul
      have hsb : bSeed a * 3 ^ (ja - jb) = bSeed b :=
        Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ jb) hmul
      have hmem : bSeed b ∈ prefixList b := by
        rw [mem_prefixList_iff]
        refine ⟨bBoundary a + (ja - jb), ?_, ?_⟩
        · have h1 : bBoundary a + (ja - jb) < bBoundary (a + 1) := by
            rw [bBoundary_succ]; omega
          exact lt_of_lt_of_le h1 (bBoundary_strictMono.monotone (Nat.succ_le_of_lt hab))
        · rw [seq_at_block a (ja - jb) (by omega), hsb]
      exact leastMissingList_not_mem (prefixList b) hmem
    · have hpow : 3 ^ jb = 3 ^ (jb - ja) * 3 ^ ja := by
        rw [← pow_add, Nat.sub_add_cancel hgt.le]
      rw [hpow, ← mul_assoc] at hmul
      have hsa : bSeed a = bSeed b * 3 ^ (jb - ja) :=
        Nat.eq_of_mul_eq_mul_right (by positivity : 0 < 3 ^ ja) hmul
      have h3ge : 3 ≤ 3 ^ (jb - ja) := by
        have h1 : 1 ≤ jb - ja := by omega
        calc 3 = 3 ^ 1 := (pow_one 3).symm
          _ ≤ 3 ^ (jb - ja) := Nat.pow_le_pow_right (by decide) h1
      have hsb_lt : bSeed b < bSeed a := by
        have hpos := bSeed_pos b
        nlinarith
      have hnot_a : bSeed b ∉ prefixList a := by
        intro hmem
        obtain ⟨k, hk, hseq⟩ := mem_prefixList_iff.mp hmem
        have hkb : k < bBoundary b := lt_trans hk (bBoundary_strictMono hab)
        exact leastMissingList_not_mem (prefixList b) (mem_prefixList_iff.mpr ⟨k, hkb, hseq⟩)
      have hle_a : bSeed a ≤ bSeed b := leastMissingList_le (bSeed_pos b) hnot_a
      omega
  rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
  · exact absurd heq (hlt_case hlt hj₁ hj₂)
  · have hpow : 3 ^ j₁ = 3 ^ j₂ :=
      Nat.eq_of_mul_eq_mul_left (bSeed_pos b₁) heq
    have hj : j₁ = j₂ := Nat.pow_right_injective (by decide : 2 ≤ 3) hpow
    rw [hj]
  · exact absurd heq.symm (hlt_case hgt hj₂ hj₁)

@[category API, AMS 11]
private lemma bSeed_strictMono : StrictMono bSeed := by
  apply strictMono_nat_of_lt_succ
  intro b
  have hnot_b : bSeed (b + 1) ∉ prefixList b := by
    intro hmem
    obtain ⟨k, hk, hseq⟩ := mem_prefixList_iff.mp hmem
    have hk' : k < bBoundary (b + 1) := lt_trans hk (bBoundary_strictMono (Nat.lt_succ_self b))
    exact leastMissingList_not_mem (prefixList (b + 1)) (mem_prefixList_iff.mpr ⟨k, hk', hseq⟩)
  have hle : bSeed b ≤ bSeed (b + 1) := leastMissingList_le (bSeed_pos (b + 1)) hnot_b
  have hne : bSeed b ≠ bSeed (b + 1) := by
    intro heq
    have hmem : bSeed (b + 1) ∈ prefixList (b + 1) := by
      rw [mem_prefixList_iff]
      refine ⟨bBoundary b, bBoundary_strictMono (Nat.lt_succ_self b), ?_⟩
      have := seq_at_block b 0 (Nat.zero_le _)
      simpa [heq] using this
    exact leastMissingList_not_mem (prefixList (b + 1)) hmem
  omega

@[category API, AMS 11]
private lemma succ_le_bSeed (b : ℕ) : b + 1 ≤ bSeed b := by
  induction b with
  | zero => exact bSeed_pos 0
  | succ b ih =>
      have hlt : bSeed b < bSeed (b + 1) := bSeed_strictMono (show b < b + 1 by omega)
      omega

@[category API, AMS 11]
private lemma seq_surjective_pos (k : ℕ) (hk : 0 < k) : ∃ n, seq n = k := by
  by_contra hnot
  push Not at hnot
  have hnot_mem : k ∉ prefixList k := by
    intro hmem
    obtain ⟨i, _, hi⟩ := mem_prefixList_iff.mp hmem
    exact hnot i hi
  have hle : bSeed k ≤ k := leastMissingList_le hk hnot_mem
  have hge : k + 1 ≤ bSeed k := succ_le_bSeed k
  omega

/-- The greedy construction yields a sequence following the rule that is a permutation of the
positive integers. -/
@[category API, AMS 11]
theorem conjecture_proved :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k :=
  ⟨seq, seq_followsRule, seq_injective, seq_surjective_pos⟩

end Proof

/--
[OEIS A331631](https://oeis.org/A331631) states:
The sequence is conjectured to be a permutation of the positive integers
(see the Crossrefs section).
-/
@[category research solved, AMS 11]
@[formal_proof using formal_conjectures at "https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/OEIS/331631.lean"]
theorem conjecture :
    ∃ a : ℕ → ℕ, FollowsRule a ∧ Function.Injective a ∧
      ∀ k > 0, ∃ n, a n = k :=
  Proof.conjecture_proved

end OeisA331631
