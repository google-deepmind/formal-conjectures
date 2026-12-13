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

import CvSL138SuffixV1
import CvSL138DominanceV1

/-! A lower bound for the last 15 coordinates. The assembly lemma checks both orientations. -/

namespace AEGIS.CvSL138SuffixV1
open Finset CvSL138IntegerCheckV1 CvSL138CentreFastV1 CvSL138AllowanceRangeV1
open CvSL138DominanceV1 CvSL138CentredMatrixV1 CvSL138CentreIntervalV1 CvSL138GramFormV1
open CvSL138BoxDataV1 CvSL138CentredTransferV1

set_option maxRecDepth 10000
set_option maxHeartbeats 2000000

def block : Finset (Fin 719) :=
  {704,705,706,707,708,709,710,711,712,713,714,715,716,717,718}

theorem start (i : Fin 719) (h : i ∈ block) : 704 ≤ i.val := by
  simp only [block, mem_insert, mem_singleton] at h
  omega

def gain (i j : Fin 719) : ℤ := (if i = j then m i j else -|m i j|) - 1

theorem data_bound : ∀ i ∈ block,
    267 * (2:ℤ)^matrixBits ≤ ∑ j ∈ block, gain i j := by
  decide +kernel

theorem pair_ok (i j : Fin 719) (hi : 704 ≤ i.val) (hij : i ≤ j) :
    checkPair cell i j = true := by
  have h := range_sound tail_ok hi i.isLt
  unfold upperRow at h
  have hj := range_sound h (show i.val ≤ j.val from hij) (by omega)
  simpa only [atPosition, dif_pos i.isLt, dif_pos j.isLt] using hj

theorem mem (i j : Fin 719) (hi : i ∈ block) (hj : j ∈ block) :
    |lowerForm i j - (m i j : ℝ) / 2 ^ matrixBits| ≤ 1 / 2 ^ matrixBits := by
  rcases le_total i j with h | h
  · have hp := pair_ok i j (start i hi) h
    simp only [checkPair, lowerFast_eq, Bool.and_eq_true] at hp
    simpa only [cell, Nat.cast_one] using lower_mem_entry i j (cell i j) hp.1
  · have hp := pair_ok j i (start j hj) h
    simp only [checkPair, lowerFast_eq, Bool.and_eq_true] at hp
    rw [lowerForm_symm i j]
    simpa only [cell, Nat.cast_one] using lower_mem_entry j i (cell i j) hp.2

theorem row_credit (i : Fin 719) (hi : i ∈ block) :
    267 ≤ ∑ j ∈ block, credit lowerForm i j := by
  have hx : (267 : ℝ) * 2^matrixBits ≤ ∑ j ∈ block, (gain i j : ℝ) := by
    exact_mod_cast data_bound i hi
  apply le_trans ((le_div_iff₀ (by positivity : (0:ℝ) < 2 ^ matrixBits)).mpr hx)
  rw [div_eq_mul_inv, sum_mul]
  refine sum_le_sum fun j hj => ?_
  rw [← div_eq_mul_inv]
  have h := abs_le.mp (mem i j hi hj)
  by_cases he : i = j
  · simp only [gain, credit, if_pos he, Int.cast_sub, Int.cast_one, sub_div]
    linarith only [h.1]
  · simp only [gain, credit, if_neg he, Int.cast_sub, Int.cast_neg, Int.cast_abs,
      Int.cast_one, sub_div, neg_div]
    suffices hx : |lowerForm i j| ≤ |(m i j : ℝ)| / 2^matrixBits + 1 / 2^matrixBits by linarith only [hx]
    rw [abs_le]
    have h1 := div_le_div_of_nonneg_right (neg_abs_le (m i j : ℝ))
      (by positivity : (0 : ℝ) ≤ 2^matrixBits)
    have h2 := div_le_div_of_nonneg_right (le_abs_self (m i j : ℝ))
      (by positivity : (0 : ℝ) ≤ 2^matrixBits)
    rw [neg_div] at h1
    constructor <;> linarith only [h.1,h.2,h1,h2]

theorem lower (z : Fin 719 → ℂ) (hz : ∀ i ∉ block, z i = 0) :
    267 * ∑ i ∈ block, ‖z i‖^2 ≤ form lowerForm z :=
  supported block lowerForm lowerForm_symm 267 row_credit z hz

theorem gap (E : ℤ → ℤ → ℝ) (τ : ℤ → ℝ)
    (hE : ∀ (m : ℤ) (n : Band), m ∈ Icc (-1500 : ℤ) 1500 →
      |E m n - entryMid m n| ≤ entryRadius m n)
    (hτ : ∀ n : Band, |τ n - midpoint (tauBox n)| ≤ radius (tauBox n))
    (z : Fin 719 → ℂ) (hz : ∀ i ∉ block, z i = 0) :
    267 * ∑ i ∈ block, ‖z i‖^2 ≤ form (compressedGap E τ) z :=
  (lower z hz).trans (CvSL138CheckedPairV1.transport E τ hE hτ z)

theorem assemble (E : Fin 719 → Fin 719 → Entry)
    (front : checkRange (upperRow E) 0 704 = true)
    (hd : ∀ i j, 704 ≤ i.val → 704 ≤ j.val → E i j = cell i j) :
    checkRange (upperRow E) 0 719 = true := by
  have back : checkRange (upperRow E) 704 15 = true := by
    apply List.all_eq_true.mpr
    intro i hi
    obtain ⟨i₀,i₁⟩ := List.mem_range'_1.mp hi
    apply List.all_eq_true.mpr
    intro j hj
    obtain ⟨j₀,j₁⟩ := List.mem_range'_1.mp hj
    have h1 : i < 719 := i₁
    have h2 : j < 719 := by omega
    have h3 := pair_ok ⟨i,h1⟩ ⟨j,h2⟩ i₀ j₀
    simp only [atPosition, dif_pos h1, dif_pos h2, checkPair]
    rw [hd _ _ i₀ (i₀.trans j₀), hd _ _ (i₀.trans j₀) i₀]
    exact h3
  exact joinRanges (n := 704) (m := 15) front back

end AEGIS.CvSL138SuffixV1
#print axioms AEGIS.CvSL138SuffixV1.data_bound
#print axioms AEGIS.CvSL138SuffixV1.lower
#print axioms AEGIS.CvSL138SuffixV1.gap
#print axioms AEGIS.CvSL138SuffixV1.assemble
