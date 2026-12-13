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

import WeilUnequalChainV1

/-! A common bound strictly below 2 times the energy for the full
von Mangoldt sum on the V3 log window, including both reciprocal samples. -/
open ArithmeticFunction
noncomputable section
namespace AEGIS.WeilShiftChainV1
open WeilWidthArchCorrelationV25 WeilWindowExhaustionV1 WeilDisjointEnergyV2
set_option maxHeartbeats 1200000

theorem three_five (g : WeilCompactSmoothGV1) (hw : LogWindowContainsV1 g (9/10)) :
    ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) 2‖ +
      ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) 4‖ ≤ 111/100 * energy g.1 := by
  have hl : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4:ℝ) = 2 * 2 by norm_num, Real.log_mul (by norm_num) (by norm_num)]
    ring
  have hl5 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 4/5 by norm_num)
  have hu5 := Real.log_le_sub_one_of_pos (show (0:ℝ) < 5/4 by norm_num)
  rw [Real.log_div (by norm_num) (by norm_num), hl] at hl5 hu5
  have h := unequal g hw (u := Real.log 3) (v := Real.log 5)
    (by linarith [Real.log_three_gt_d9])
    (by linarith [Real.log_two_gt_d9, Real.log_three_lt_d9])
    (by linarith [Real.log_three_gt_d9])
  have h3 := reciprocal_bound g 2 (by decide)
  have h5 := reciprocal_bound g 4 (by decide)
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat,
    vonMangoldt_apply_prime (show Nat.Prime 3 by decide),
    vonMangoldt_apply_prime (show Nat.Prime 5 by decide)] at h3 h5
  refine (add_le_add ?_ ?_).trans h
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 3)
    rw [← mul_assoc]
    refine h3.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hl3 : 173/100 < Real.sqrt 3 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
    linarith [Real.log_three_lt_d9]
  · apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 5)
    rw [← mul_assoc]
    refine h5.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
    have hl' : 222/100 < Real.sqrt 5 := by
      nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 5 by norm_num), Real.sqrt_nonneg 5]
    linarith [Real.log_two_lt_d9]

theorem joint (g : WeilCompactSmoothGV1) (hw : LogWindowContainsV1 g (9/10)) :
    ‖WeilPrimeSumV1 (WeilAutocorrelationV1 g)‖ ≤ 999/500 * energy g.1 := by
  let T := WeilPrimeTermV1 (WeilAutocorrelationV1 g)
  have h24 := pair g hw (by linarith [Real.log_two_gt_d9])
  have h35 := three_five g hw
  have hk : rate ≤ 1281/1000 := by
    unfold rate
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 17 by norm_num)]
  have hd : Real.log 2 * rate ≤ 888/1000 := by
    have h := mul_le_mul_of_nonneg_left hk (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2))
    linarith [Real.log_two_lt_d9]
  have h0 : WeilPrimeTermV1 (WeilAutocorrelationV1 g) 0 = 0 := by simp [WeilPrimeTermV1]
  change ‖∑' n, T n‖ ≤ _
  rw [tsum_eq_sum (s := Finset.range 5) (fun n hn => after_five g hw n
    (by simpa only [Finset.mem_range, not_lt] using hn))]
  refine (norm_sum_le _ _).trans ?_
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, h0, norm_zero, zero_add]
  linarith only [h24, h35, mul_le_mul_of_nonneg_right hd (energy_nonnegative g.1)]

theorem arithmetic_error (g : WeilCompactSmoothGV1) {L : ℝ}
    (hw : LogWindowContainsV1 g L) (hl : L ≤ 9/10) :
    ‖WeilExplicitRightSideV1 (WeilAutocorrelationV1 g) -
      (WeilArchimedeanConstantV1 * WeilAutocorrelationV1 g 1 +
        WeilArchimedeanIntegralV1 (WeilAutocorrelationV1 g))‖ ≤
      999/500 * energy g.1 := by
  rw [WeilExplicitRightSideV1, add_assoc, add_sub_cancel_right]
  exact joint g (fun _ ht => ⟨(neg_le_neg hl).trans (hw ht).1, (hw ht).2.trans hl⟩)

end AEGIS.WeilShiftChainV1
#print axioms AEGIS.WeilShiftChainV1.three_five
#print axioms AEGIS.WeilShiftChainV1.joint
#print axioms AEGIS.WeilShiftChainV1.arithmetic_error
