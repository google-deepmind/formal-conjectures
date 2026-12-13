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

import CvSL138PairGapV1

/-! A row bound for complex vectors supported on a finite set. -/

namespace AEGIS.CvSL138DominanceV1
open Finset CvSL138GramFormV1
open scoped ComplexConjugate

noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

def credit (A : ι → ι → ℝ) (i j : ι) : ℝ := if i = j then A i j else -|A i j|

omit [Fintype ι] in
private theorem edge (A : ι → ι → ℝ) (z : ι → ℂ) (i j : ι) :
    credit A i j * ‖z i‖^2 + credit A i j * ‖z j‖^2 ≤
      2 * (z i * conj (z j) * (A i j : ℂ)).re := by
  unfold credit
  split_ifs with h
  · subst j
    simp only [Complex.sq_norm, Complex.normSq_apply, Complex.mul_re, Complex.conj_re,
      Complex.conj_im, Complex.ofReal_im, Complex.ofReal_re]
    exact le_of_eq (by ring)
  · have h0 := neg_abs_le (z i * conj (z j) * (A i j : ℂ)).re
    have h1 := Complex.abs_re_le_norm (z i * conj (z j) * (A i j : ℂ))
    rw [norm_mul, norm_mul, Complex.norm_conj, Complex.norm_real, Real.norm_eq_abs] at h1
    have h2 := mul_nonneg (abs_nonneg (A i j)) (sq_nonneg (‖z i‖ - ‖z j‖))
    linarith only [h0, h1, h2]

theorem supported (s : Finset ι) (A : ι → ι → ℝ) (hs : ∀ i j, A i j = A j i)
    (k : ℝ) (hd : ∀ i ∈ s, k ≤ ∑ j ∈ s, credit A i j)
    (z : ι → ℂ) (hz : ∀ i ∉ s, z i = 0) :
    k * ∑ i ∈ s, ‖z i‖^2 ≤ form A z := by
  have sym (i j) : credit A i j = credit A j i := by
    by_cases h : i = j
    · rw [h]
    · simp only [credit, if_neg h, if_neg (Ne.symm h), hs i j]
  let F := fun i j => z i * conj (z j) * (A i j : ℂ)
  have hf : form A z = ∑ i ∈ s, ∑ j ∈ s, (F i j).re := by
    simp only [form, Complex.re_sum]
    rw [← sum_subset (subset_univ s) (fun i _ hi => by simp [hz i hi])]
    exact sum_congr rfl fun i _ => (sum_subset (subset_univ s)
      (fun j _ hj => by simp [hz j hj])).symm
  have b : k * ∑ i ∈ s, ‖z i‖^2 ≤ ∑ i ∈ s, ∑ j ∈ s, credit A i j * ‖z i‖^2 := by
    rw [mul_sum]
    exact sum_le_sum fun i hi => by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right (hd i hi) (sq_nonneg _)
  have c : k * ∑ i ∈ s, ‖z i‖^2 ≤ ∑ i ∈ s, ∑ j ∈ s, credit A i j * ‖z j‖^2 := by
    rw [sum_comm]
    exact b.trans_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [sym i j])
  rw [hf]
  apply le_of_mul_le_mul_left _ (by norm_num : (0:ℝ) < 2)
  rw [two_mul]
  refine (add_le_add b c).trans ?_
  simp only [← sum_add_distrib, mul_sum]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => edge A z i j
end
end AEGIS.CvSL138DominanceV1
#print axioms AEGIS.CvSL138DominanceV1.supported
