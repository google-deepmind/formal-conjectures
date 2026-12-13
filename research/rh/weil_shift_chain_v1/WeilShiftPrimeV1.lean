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

import WeilShiftSineV1

/-! Apply the orbit estimate to the actual prime-power terms, including
the reciprocal sample. Here p=n+1. Primality of p is not assumed. -/
open Complex ArithmeticFunction
open scoped ComplexConjugate
noncomputable section
namespace AEGIS.WeilShiftChainV1
open WeilWidthArchCorrelationV25 WeilWindowExhaustionV1 WeilDisjointEnergyV2
set_option maxHeartbeats 800000

theorem reciprocal_bound (g : WeilCompactSmoothGV1) (n : ℕ) (hn : 0 < n) :
    Real.sqrt (↑(n+1 : ℕ)) * ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) n‖ ≤
      2 * vonMangoldt (n+1) * ‖logCorrelationV25 g (Real.log (↑(n+1:ℕ)))‖ := by
  let p : ℝ := ↑(n+1 : ℕ)
  have hp : 1 < p := by unfold p; exact_mod_cast Nat.succ_lt_succ hn
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hp' : (p : ℂ) ≠ 0 := ofReal_ne_zero.mpr hp0.ne'
  let z := WeilAutocorrelationV1 g p
  have hz : ‖logCorrelationV25 g (Real.log p)‖ = Real.sqrt p * ‖z‖ := by
    rw [logCorrelation_eq_autocorrelation_v25, Real.exp_half, Real.exp_log hp0,
      norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  have he : WeilPrimeTermV1 (WeilAutocorrelationV1 g) n =
      (vonMangoldt (n+1) : ℂ) * (z + conj z) := by
    have hc : ((n+1 : ℕ) : ℂ) = (p : ℂ) := (ofReal_natCast _).symm
    simp only [WeilPrimeTermV1, hc, p, weil_autocorrelation_reciprocal_v1 g hp0,
      ← mul_assoc (1 / _ : ℂ), div_mul_cancel₀ _ hp', one_mul, z]
  rw [he, norm_mul, norm_real, Real.norm_eq_abs, abs_of_nonneg vonMangoldt_nonneg]
  calc
    _ ≤ Real.sqrt p * (vonMangoldt (n+1) * (‖z‖ + ‖conj z‖)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (norm_add_le _ _) vonMangoldt_nonneg)
        (Real.sqrt_nonneg _)
    _ = 2 * vonMangoldt (n+1) * (Real.sqrt p * ‖z‖) := by rw [norm_conj]; ring
    _ = _ := congrArg (2 * vonMangoldt (n+1) * ·) hz.symm

theorem prime (g : WeilCompactSmoothGV1) {L : ℝ} (hw : LogWindowContainsV1 g L)
    (n : ℕ) (hn : 0 < n) {N : ℕ} (hN : 0 < N)
    (hs : 2 * L < N * Real.log (↑(n+1 : ℕ))) :
    Real.sqrt (↑(n+1 : ℕ)) * ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) n‖ ≤
      2 * vonMangoldt (n+1) * (Real.cos (Real.pi / (N+1)) * energy g.1) := by
  have hp : (1:ℝ) < ↑(n+1:ℕ) := by exact_mod_cast Nat.succ_lt_succ hn
  exact (reciprocal_bound g n hn).trans (mul_le_mul_of_nonneg_left
    (sine g hw (Real.log_pos hp) hN hs) (mul_nonneg (by norm_num) vonMangoldt_nonneg))

theorem at_two (g : WeilCompactSmoothGV1) (hw : LogWindowContainsV1 g (9/10)) :
    ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) 1‖ ≤ vonMangoldt 2 * energy g.1 := by
  have h := prime g hw 1 (by decide) (N := 3) (by decide)
    (by norm_num; linarith [Real.log_two_gt_d9])
  norm_num only [Nat.reduceAdd, Nat.cast_ofNat, show (3:ℝ)+1 = 4 by norm_num,
    Real.cos_pi_div_four] at h
  apply le_of_mul_le_mul_left _ (by positivity : 0 < Real.sqrt 2)
  rw [show Real.sqrt 2 * (vonMangoldt 2 * energy g.1) =
      2 * vonMangoldt 2 * (Real.sqrt 2 / 2 * energy g.1) by ring]
  exact h

theorem from_three (g : WeilCompactSmoothGV1) (hw : LogWindowContainsV1 g (9/10))
    (n : ℕ) (hn : 2 ≤ n) :
    Real.sqrt (↑(n+1 : ℕ)) * ‖WeilPrimeTermV1 (WeilAutocorrelationV1 g) n‖ ≤
      vonMangoldt (n+1) * energy g.1 := by
  have h := prime g hw n (by omega) (N := 2) (by decide) (by
    have h3 : (3:ℝ) ≤ ↑(n+1:ℕ) := by exact_mod_cast (show 3 ≤ n+1 by omega)
    push_cast at *
    linarith [Real.log_three_gt_d9, Real.log_le_log (by norm_num) h3])
  norm_num only [Nat.cast_ofNat, show (2:ℝ)+1 = 3 by norm_num, Real.cos_pi_div_three] at h
  convert h using 1
  ring

end AEGIS.WeilShiftChainV1
#print axioms AEGIS.WeilShiftChainV1.reciprocal_bound
#print axioms AEGIS.WeilShiftChainV1.prime
#print axioms AEGIS.WeilShiftChainV1.at_two
#print axioms AEGIS.WeilShiftChainV1.from_three
