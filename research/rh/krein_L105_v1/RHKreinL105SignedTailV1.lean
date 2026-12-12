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

import RHKreinL105TailV1

/-! The five boundary terms have two common phases. Bounding the corresponding
two-vector before taking absolute values retains a quadratic saving for the hat bound. -/

set_option autoImplicit false
noncomputable section
namespace AEGIS.L105SignedTail

open RHKreinL105TailV1 RHKreinL105CheckerV1 RHKreinL105DataV1
open RHKreinL105TMV1 RHKreinPrimeSymbolV1 RHKreinSymbolIntegrationV1

private theorem phase_bound (x y u r : ℝ) (hr : 0 ≤ r) (h : x^2 + y^2 ≤ r^2) :
    -(r) ≤ x * Real.cos u + y * Real.sin u := by
  have identity : (x * Real.cos u + y * Real.sin u)^2 +
      (x * Real.sin u - y * Real.cos u)^2 = x^2 + y^2 := by
    linear_combination (x^2 + y^2) * Real.sin_sq_add_cos_sq u
  have hsq : (x * Real.cos u + y * Real.sin u)^2 ≤ r^2 :=
    le_trans (le_add_of_nonneg_right (sq_nonneg _)) (identity.trans_le h)
  exact (abs_le.mp (le_of_sq_le_sq (by simpa only [sq_abs] using hsq) hr)).1

private theorem polynomial (t : ℝ) (ht : 100 ≤ t) :
    ((dq 0 : ℝ) + dq 2 * t^2 + dq 4 * t^4)^2 +
      ((dq 1 : ℝ) * t + dq 3 * t^3)^2 ≤ ((dq 4 : ℝ) * t^4 - 7400 * t^2)^2 := by
  have hc6 : 0 ≤ -14800 * (dq 4 : ℝ) - 2 * dq 2 * dq 4 - (dq 3 : ℝ)^2 := by
    exact_mod_cast (by decide +kernel : 0 ≤ -14800 * dq 4 - 2 * dq 2 * dq 4 - (dq 3)^2)
  have hc4 : (60000000 : ℝ) ≤ 7400^2 - (dq 2 : ℝ)^2 - 2 * dq 0 * dq 4 - 2 * dq 1 * dq 3 := by
    exact_mod_cast (by decide +kernel :
      60000000 ≤ 7400^2 - (dq 2)^2 - 2 * dq 0 * dq 4 - 2 * dq 1 * dq 3)
  have hc2 : 0 ≤ -2 * (dq 0 : ℝ) * dq 2 - (dq 1 : ℝ)^2 := by
    exact_mod_cast (by decide +kernel : 0 ≤ -2 * dq 0 * dq 2 - (dq 1)^2)
  have hc0 : (dq 0 : ℝ)^2 ≤ 60000000 * 100^4 := by
    exact_mod_cast (by decide +kernel : (dq 0)^2 ≤ 60000000 * 100^4)
  have ht4 : (100 : ℝ)^4 ≤ t^4 := pow_le_pow_left₀ (by norm_num) ht 4
  have ht0 : 0 ≤ t := by linarith
  linear_combination t^6 * hc6 + t^4 * hc4 + t^2 * hc2 + hc0 + 60000000 * ht4

theorem delta_lower (t : ℝ) (ht : 100 ≤ t) :
    -((dq 4 : ℝ) * t^4 - 7400 * t^2) ≤ deltaFun t := by
  have hd : (2 : ℝ) ≤ dq 4 := by exact_mod_cast (by decide +kernel : 2 ≤ dq 4)
  have hsq : (100 : ℝ)^2 ≤ t^2 := pow_le_pow_left₀ (by norm_num) ht 2
  have hr : 0 ≤ (dq 4 : ℝ) * t^4 - 7400 * t^2 := by
    have h : 0 ≤ (dq 4 : ℝ) * t^2 - 7400 := by nlinarith
    calc
      0 ≤ ((dq 4 : ℝ) * t^2 - 7400) * t^2 := mul_nonneg h (sq_nonneg t)
      _ = _ := by ring
  have h := phase_bound _ _ (t * L105) _ hr (polynomial t ht)
  unfold deltaFun
  linarith

theorem hat_lower_sin (t : ℝ) (ht : 0 < t) :
    -(400 * Real.sin (t/100)^2 * (absSum cqList : ℝ) / t^2) ≤ hatFun t := by
  have hS := abs_hatSumL_le cqList (107 / 100) t
  have hhat : |hatFun t| ≤ 2 / 50 * Real.sinc (t / 100)^2 * absSum cqList := by
    unfold hatFun
    rw [abs_mul, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 / 50),
      abs_of_nonneg (sq_nonneg _)]
    exact mul_le_mul_of_nonneg_left hS (by positivity)
  rw [Real.sinc_of_ne_zero (by positivity : t / 100 ≠ 0),
      show 2 / 50 * (Real.sin (t / 100) / (t / 100))^2 * (absSum cqList : ℝ) =
        400 * Real.sin (t / 100)^2 * (absSum cqList : ℝ) / t^2 by field_simp; ring] at hhat
  exact (abs_le.mp hhat).1

theorem hat_lower (t : ℝ) (ht : 0 < t) :
    -(400 * (absSum cqList : ℝ) / t^2) ≤ hatFun t := by
  apply le_trans _ (hat_lower_sin t ht)
  apply neg_le_neg
  apply div_le_div_of_nonneg_right _ (sq_nonneg t)
  apply mul_le_mul_of_nonneg_right _ (by exact_mod_cast absSum_nonneg cqList)
  nlinarith [Real.sin_sq_add_cos_sq (t / 100), sq_nonneg (Real.cos (t/100))]

theorem signed_tail (t : ℝ) (ht : 245 ≤ t) : 0 ≤ Fcert t := by
  have ht0 : 0 < t := by linarith
  have hk : (2682/1000 : ℝ) ≤ symbol t := by
    have h : (2682 / 1000 : ℝ) ≤ (kappa 120 256 245 : ℝ) := by
      have q : 2682 / 1000 ≤ kappa 120 256 245 := by decide +kernel
      have r := (Rat.cast_le (K := ℝ)).mpr q
      push_cast at r
      exact r
    exact h.trans (symbol_tail 120 256 245 t (by norm_num) (by simpa using ht))
  have hW : t^4 ≤ (t^2 + 1/4)^2 := by nlinarith [sq_nonneg t]
  have hWk : t^4 * (2682/1000) ≤ (t^2 + 1/4)^2 * symbol t :=
    mul_le_mul hW hk (by norm_num) (by positivity)
  have hd : (dq 4 : ℝ) ≤ 2682/1000 := by
    have q : dq 4 ≤ 2682/1000 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at r
    exact r
  have hn : 400 * (absSum cqList : ℝ) ≤ (2682/1000 - (dq 4 : ℝ)) * 245^6 + 7400 * 245^4 := by
    have q : 400 * absSum cqList ≤ (2682/1000 - dq 4) * 245^6 + 7400 * 245^4 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at r
    exact r
  have he : 400 * (absSum cqList : ℝ) / t^2 ≤ (2682/1000 - (dq 4 : ℝ)) * t^4 + 7400 * t^2 := by
    rw [div_le_iff₀ (by positivity : 0 < t^2)]
    calc
      _ ≤ (2682/1000 - (dq 4 : ℝ)) * 245^6 + 7400 * 245^4 := hn
      _ ≤ (2682/1000 - (dq 4 : ℝ)) * t^6 + 7400 * t^4 :=
        add_le_add (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 6) (sub_nonneg.mpr hd))
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 4) (by norm_num))
      _ = _ := by ring
  unfold Fcert
  have h100 : 100 ≤ t := by linarith
  linarith only [hWk, he, delta_lower t h100, hat_lower t ht0]

private theorem sin_short (t : ℝ) (hl : 2351/10 ≤ t) (hu : t ≤ 245) :
    Real.sin (t / 100)^2 ≤ (3/4 : ℝ)^2 := by
  have hp := Real.pi_lt_d2
  have hq := Real.pi_gt_three
  have hy := Real.sin_le_sin_of_le_of_le_pi_div_two
    (x := Real.pi - t/100) (y := Real.pi/4 + 1/50) (by linarith) (by linarith) (by linarith)
  have hz := (abs_le.mp (Real.abs_sin_sub_sin_le (Real.pi/4 + 1/50) (Real.pi/4))).2
  rw [add_sub_cancel_left, abs_of_pos (by norm_num : (0:ℝ) < 1/50), Real.sin_pi_div_four] at hz
  have hs : Real.sqrt 2 ≤ 29/20 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
  rw [Real.sin_pi_sub] at hy
  exact pow_le_pow_left₀ (Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith))
    (by linarith) 2

/-- From the start of batch 075 to the unrestricted phase estimate, sin² is at most 9/16. -/
theorem signed_tail_from_2351_over_10 (t : ℝ) (ht : 2351/10 ≤ t) : 0 ≤ Fcert t := by
  rcases le_total 245 t with hu | hu
  · exact signed_tail t hu
  have ht0 : 0 < t := by linarith
  have hk : (264/100 : ℝ) ≤ symbol t := by
    have q : 264 / 100 ≤ kappa 120 256 (2351/10) := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at r
    exact r.trans (symbol_tail 120 256 (2351/10) t (by norm_num) (by push_cast; exact ht))
  have hd : (dq 4 : ℝ) ≤ 2666/1000 := by
    have q : dq 4 ≤ 2666/1000 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at r
    exact r
  have hWk : t^4 * (264/100) ≤ (t^2 + 1/4)^2 * symbol t :=
    mul_le_mul (by nlinarith [sq_nonneg t]) hk (by norm_num) (by positivity)
  have hhat : 400 * Real.sin (t/100)^2 * (absSum cqList : ℝ) / t^2 ≤ 5800 * t^2 := by
    rw [div_le_iff₀ (by positivity : 0 < t^2)]
    have q : 400 * (3/4)^2 * absSum cqList ≤ 5800 * (2351/10)^4 := by decide +kernel
    have r := (Rat.cast_le (K := ℝ)).mpr q
    push_cast at r
    calc
      _ ≤ 400 * (3/4)^2 * (absSum cqList : ℝ) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (sin_short t ht hu) (by norm_num))
          (by exact_mod_cast absSum_nonneg cqList)
      _ ≤ 5800 * (2351/10)^4 := r
      _ ≤ 5800 * t^4 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) ht 4) (by norm_num)
      _ = _ := by ring
  have loss : ((dq 4 : ℝ) - 264/100) * t^4 ≤ 1600 * t^2 := by
    have hsq : t^2 ≤ (245 : ℝ)^2 := pow_le_pow_left₀ ht0.le hu 2
    have h : ((dq 4 : ℝ) - 264/100) * t^2 ≤ 1600 := by
      nlinarith only [hd, hsq, sq_nonneg t]
    calc
      _ = (((dq 4 : ℝ) - 264/100) * t^2) * t^2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right h (sq_nonneg t)
  unfold Fcert
  have h100 : 100 ≤ t := by linarith
  linarith only [hWk, hhat, loss, delta_lower t h100, hat_lower_sin t ht0]

theorem even_signed_tail (t : ℝ) (ht : 2351/10 ≤ |t|) : 0 ≤ Fcert t := by
  have h := signed_tail_from_2351_over_10 |t| ht
  rcases le_total 0 t with ht0 | ht0
  · rwa [abs_of_nonneg ht0] at h
  · rwa [abs_of_nonpos ht0, Fcert_even] at h

/-- The first 75 original batches and the signed tail suffice for the original interval. -/
theorem finite_of_prefix
    (h : ∀ t : ℝ, ((0 : ℚ) : ℝ) ≤ t → t ≤ ((2351/10 : ℚ) : ℝ) → 0 ≤ Fcert t) :
    ∀ t : ℝ, ((0 : ℚ) : ℝ) ≤ t → t ≤ ((3000 : ℚ) : ℝ) → 0 ≤ Fcert t := by
  intro t ht _
  rcases le_total t (2351/10) with hle | hge
  · exact h t ht (by push_cast; exact hle)
  · exact signed_tail_from_2351_over_10 t hge

theorem absolute_budget_fails_at_cutoff : tailCheck 120 256 (2351/10) = false := by
  decide +kernel

end AEGIS.L105SignedTail

#print axioms AEGIS.L105SignedTail.finite_of_prefix
#print axioms AEGIS.L105SignedTail.delta_lower
#print axioms AEGIS.L105SignedTail.signed_tail_from_2351_over_10
#print axioms AEGIS.L105SignedTail.even_signed_tail
#print axioms AEGIS.L105SignedTail.absolute_budget_fails_at_cutoff
