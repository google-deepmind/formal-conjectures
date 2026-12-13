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

import CvSL138MirrorBasisV1
import CvSL138DominanceV1

/-!
# Checking a signed two-sector Gram factor in the true L138 coordinates

The factor consists of the transposed integer Cholesky blocks divided by
2^112. One residual row includes its couplings to the opposite sector.
No sign assumption on an unknown Weil packet enters this finite check.
-/
namespace AEGIS.CvSL138MirrorV1
open Finset CvSL138CentredMatrixV1 CvSL138GramFormV1 CvSL138GapBoundV1
open CvSL138PerturbationV1 CvSL138DominanceV1
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1600000

abbrev Idx := Fin 719
def ke : ℝ := 255 / 2^42
def ko : ℝ := 311 / 2^35

def symCols (i : Band) (j : Idx) : ℝ := (coeffMatrix i j + coeffMatrix (back i) j) / 2
def antiCols (i : Band) (j : Idx) : ℝ := (coeffMatrix i j - coeffMatrix (back i) j) / 2
def pivots (b : Bool) : Idx → ℝ := if b then coeffMatrix p1 else coeffMatrix p0

theorem sym_eval (z : Idx → ℂ) : rowEval symCols z = even (lift z) := by
  funext i
  simp only [rowEval, even, lift, symCols, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_add]
  simp only [div_eq_mul_inv, sum_mul, ← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem anti_eval (z : Idx → ℂ) : rowEval antiCols z = odd (lift z) := by
  funext i
  simp only [rowEval, odd, lift, antiCols, Complex.ofReal_div, Complex.ofReal_ofNat, Complex.ofReal_sub]
  simp only [div_eq_mul_inv, sum_mul, ← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem pivots_eval (z : Idx → ℂ) :
    energy (rowEval pivots z) = ‖lift z p0‖^2 + ‖lift z p1‖^2 := by
  rw [energy, Fintype.sum_bool, add_comm]
  rfl

def adjusted (i j : Idx) : ℝ :=
  lowerForm i j - allowance * gram pivots i j -
    ke * gram symCols i j - ko * gram antiCols i j

abbrev Factor := Idx → Idx → ℤ
def scaled (F : Factor) (k i : Idx) : ℝ := (F i k : ℝ) / 2^112
def residual (F : Factor) (i j : Idx) : ℝ :=
  compress changeBasis adjusted i j - gram (scaled F) i j

theorem adjusted_symm (i j : Idx) : adjusted i j = adjusted j i := by
  unfold adjusted
  rw [lowerForm_symm i j, gram_symm pivots i j, gram_symm symCols i j, gram_symm antiCols i j]

theorem residual_symm (F : Factor) (i j : Idx) : residual F i j = residual F j i := by
  unfold residual
  rw [compress_symm changeBasis adjusted adjusted_symm i j, gram_symm (scaled F) i j]

theorem weighted (F : Factor) (hf : ∀ i, 0 ≤ ∑ j, credit (residual F) i j)
    (z : Idx → ℂ) :
    ke * energy (even (lift z)) + ko * energy (odd (lift z)) +
      allowance * (‖lift z p0‖^2 + ‖lift z p1‖^2) ≤ form lowerForm z := by
  obtain ⟨y, rfl⟩ := mix_bijective.2 z
  have hr := supported univ (residual F) (residual_symm F) 0
    (fun i _ => hf i) y (by simp)
  unfold residual at hr
  rw [zero_mul, form_sub, form_compress, form_gram] at hr
  have h : 0 ≤ form adjusted (mix y) :=
    le_trans (show 0 ≤ energy (rowEval (scaled F) y) from
      sum_nonneg fun _ _ => sq_nonneg _) (sub_nonneg.mp hr)
  unfold adjusted at h
  rw [form_sub, form_sub, form_sub, form_scale, form_scale, form_scale,
      form_gram, form_gram, form_gram, sym_eval, anti_eval, pivots_eval] at h
  linarith only [h]

theorem uniform (F : Factor) (hf : ∀ i, 0 ≤ ∑ j, credit (residual F) i j)
    (z : Idx → ℂ) : ke * energy z ≤ form lowerForm z := by
  refine le_trans ?_ (weighted F hf z)
  have he : energy z ≤ energy (lift z) := by rw [lift_energy]; exact le_add_of_nonneg_left (by positivity)
  have ho : 0 ≤ energy (odd (lift z)) := sum_nonneg fun _ _ => sq_nonneg _
  have ht := mul_le_mul_of_nonneg_left he (by norm_num [ke] : 0 ≤ ke)
  rw [energy_split, mul_add] at ht
  exact ht.trans ((add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (by norm_num [ke, ko] : ke ≤ ko) ho)).trans
      (le_add_of_nonneg_right (mul_nonneg (by norm_num [allowance]) (by positivity))))

end
end AEGIS.CvSL138MirrorV1
#print axioms AEGIS.CvSL138MirrorV1.weighted
#print axioms AEGIS.CvSL138MirrorV1.uniform
