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

import WeilDyadicChainV1

/-! A sharper bound on the actual 2,4 pair and on the prime sum for
the later V3 half-width. The term at 4 has weight Λ(4) = log 2. -/
open ArithmeticFunction
noncomputable section
namespace AEGIS.WeilShiftChainV1
open WeilWidthArchCorrelationV25 WeilWindowExhaustionV1 WeilDisjointEnergyV2
set_option maxHeartbeats 1200000

theorem pair (g : WeilCompactSmoothGV1) {L : ℝ} (hw : LogWindowContainsV1 g L)
    (hs : 2 * L < 3 * Real.log 2) :
    ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) 1‖ +
      ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) 3‖ ≤
      Real.log 2 * (rate * energy g.1) := by
  have ht := Real.log_pos (show (1:ℝ) < 2 by norm_num)
  have hh := double g hw ht hs
  have h2 := reciprocal_bound g 1 (by decide)
  have h4 := reciprocal_bound g 3 (by decide)
  have hv : vonMangoldt 4 = vonMangoldt 2 :=
    vonMangoldt_apply_pow (n := 2) (k := 2) (by decide)
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hsq : Real.sqrt 4 = 2 := by norm_num
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, hv, vonMangoldt_apply_prime Nat.prime_two,
    hsq, hl] at h2 h4
  have ht2 : ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) 1‖ ≤
      Real.log 2 * (Real.sqrt 2 * ‖logCorrelationV25 g (Real.log 2)‖) := by
    apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2)
    refine h2.trans_eq ?_
    rw [← mul_assoc (Real.log 2), ← mul_assoc, mul_left_comm (Real.sqrt 2),
      ← pow_two, Real.sq_sqrt (by norm_num)]
    ring
  linarith only [ht2, h4, mul_le_mul_of_nonneg_left hh ht.le]

theorem after_five (g : WeilCompactSmoothGV1) (hw : LogWindowContainsV1 g (9/10))
    (n : ℕ) (hn : 5 ≤ n) : WeilPrimeTermV1 (WeilAutocorrelationV1 g) n = 0 := by
  by_cases h5 : n = 5
  · subst n
    have hc : vonMangoldt 6 = 0 := vonMangoldt_eq_zero_iff.mpr (by decide)
    simp only [WeilPrimeTermV1, Nat.reduceAdd, hc, Complex.ofReal_zero, zero_mul]
  have h7 : 7 ≤ n+1 := by omega
  have hlog : 2 * (9 / 10 : ℝ) < Real.log (↑(n+1:ℕ)) := by
    have hl := Real.log_le_log (by norm_num : (0:ℝ) < 3 * 2^4)
      (show (3:ℝ)*2^4 ≤ (7:ℝ)^2 by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), Real.log_pow, Real.log_pow] at hl
    norm_num at hl
    exact lt_of_lt_of_le (by linarith [Real.log_three_gt_d9, Real.log_two_gt_d9])
      (Real.log_le_log (by norm_num : (0:ℝ) < 7) (by exact_mod_cast h7))
  have h := prime g hw n (by omega) (N:=1) (by decide) (by simpa using hlog)
  rw [Nat.cast_one, one_add_one_eq_two, Real.cos_pi_div_two, zero_mul, mul_zero] at h
  exact norm_le_zero_iff.mp (nonpos_of_mul_nonpos_right h (by positivity))

theorem whole (g : WeilCompactSmoothGV1) (hw : LogWindowContainsV1 g (9/10)) :
    ‖WeilPrimeSumV1 (WeilAutocorrelationV1 g)‖ ≤
      (rate * Real.log 2 + Real.log 3 / Real.sqrt 3 + Real.log 5 / Real.sqrt 5) * energy g.1 := by
  let T := WeilPrimeTermV1 (WeilAutocorrelationV1 g)
  have h2 := pair g hw (by linarith [Real.log_two_gt_d9])
  have h3 := from_three g hw 2 (by decide)
  have h5 := from_three g hw 4 (by decide)
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat,
    vonMangoldt_apply_prime (show Nat.Prime 3 by decide),
    vonMangoldt_apply_prime (show Nat.Prime 5 by decide)] at h3 h5
  have hh3 : ‖T 2‖ ≤ Real.log 3 / Real.sqrt 3 * energy g.1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h3
  have hh5 : ‖T 4‖ ≤ Real.log 5 / Real.sqrt 5 * energy g.1 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact h5
  have h0 : WeilPrimeTermV1 (WeilAutocorrelationV1 g) 0 = 0 := by simp [WeilPrimeTermV1]
  change ‖∑' n, T n‖ ≤ _
  rw [tsum_eq_sum (s := Finset.range 5) (fun n hn => after_five g hw n
    (by simpa only [Finset.mem_range, not_lt] using hn))]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, norm_zero, zero_add]
  unfold T at hh3 hh5
  linarith only [h2, hh3, hh5]

end AEGIS.WeilShiftChainV1
#print axioms AEGIS.WeilShiftChainV1.pair
#print axioms AEGIS.WeilShiftChainV1.after_five
#print axioms AEGIS.WeilShiftChainV1.whole
