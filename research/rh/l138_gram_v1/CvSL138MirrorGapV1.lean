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

import CvSL138MirrorV1

/-!
# Exact parity identity for the 719 complex coordinates

The charge in CvSL138CentredMatrixV1.lowerForm is on the nonpivot
coordinates. After reflection the missing positive frequency matters.
The final formula returns the two omitted diagonal terms with their sign.
-/

namespace AEGIS.CvSL138MirrorV1

open Finset CvSL138CentredMatrixV1 CvSL138GramFormV1 CvSL138GapBoundV1
open CvSL138FrequencyBasisV1 CvSL138PerturbationV1 CvSL138CentredTransferV1
open scoped ComplexConjugate
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def even (x : Band → ℂ) (i : Band) : ℂ := (x i + x (back i)) / 2
def odd (x : Band → ℂ) (i : Band) : ℂ := (x i - x (back i)) / 2

theorem even_back (x : Band → ℂ) (i : Band) : even x (back i) = even x i := by
  simp only [even, back_back, add_comm]

theorem odd_back (x : Band → ℂ) (i : Band) : odd x (back i) = -odd x i := by
  simp only [odd, back_back]
  ring

theorem form_even_odd (A : Band → Band → ℝ)
    (hA : ∀ i j, A (back i) (back j) = A i j) (x : Band → ℂ) :
    form A x = form A (even x) + form A (odd x) := by
  let q := fun i j => x i * conj (x j) * (A i j : ℂ)
  have h : (∑ i, ∑ j, q (back i) (back j)) = ∑ i, ∑ j, q i j :=
    Fintype.sum_equiv back _ _ (fun i => Equiv.sum_comp back (q (back i)))
  have e (i j : Band) :
      2 * (even x i * conj (even x j) * (A i j : ℂ) +
           odd x i * conj (odd x j) * (A i j : ℂ)) = q i j + q (back i) (back j) := by
    simp only [even, odd, q, hA, map_div₀, map_add, map_sub, map_ofNat]
    ring
  unfold form
  rw [← Complex.add_re]
  apply congrArg Complex.re
  apply mul_left_cancel₀ (show (2:ℂ) ≠ 0 by norm_num)
  conv_rhs =>
    simp only [← sum_add_distrib, mul_sum, e]
  rw [show (∑ i, ∑ j, (q i j + q (back i) (back j))) =
      (∑ i, ∑ j, q i j) + ∑ i, ∑ j, q (back i) (back j) by simp only [sum_add_distrib], h, two_mul]

def lift (z : Fin 719 → ℂ) := rowEval coeffMatrix z
def p0 : Band := ⟨0, by norm_num [modes]⟩
def p1 : Band := ⟨1, by norm_num [modes]⟩
def slot (i : Fin 719) : Band :=
  ⟨mode i, by have h := i.isLt; simp only [modes, mem_Icc, mode]; split_ifs <;> omega⟩

theorem slot_value (z : Fin 719 → ℂ) (i : Fin 719) : lift z (slot i) = z i := by
  have h : mode i ≠ 0 ∧ mode i ≠ 1 := by
    unfold mode
    split_ifs <;> omega
  unfold lift rowEval
  rw [sum_eq_single i]
  · simp [coeffMatrix, slot, basis, h.1, h.2]
  · intro j _ hji
    have hj : mode j ≠ mode i := fun e => hji (mode_injective e)
    simp [coeffMatrix, slot, basis, h.1, h.2, hj]
  · simp

theorem band_sum (f : Band → ℝ) :
    (∑ n, f n) = f p0 + f p1 + ∑ i, f (slot i) := by
  let g := fun n : ℤ => if h : n ∈ modes then (f ⟨n,h⟩ : ℂ) else 0
  have e (n : Band) : g n = (f n : ℂ) := dif_pos n.property
  have hg := sum_modes g
  rw [← sum_coe_sort] at hg
  change (∑ n : Band, g n) = g p0 + g p1 + ∑ i, g (slot i) at hg
  apply Complex.ofReal_injective
  simpa only [e, Complex.ofReal_add, Complex.ofReal_sum] using hg

theorem lift_energy (z : Fin 719 → ℂ) :
    energy (lift z) = ‖lift z p0‖^2 + ‖lift z p1‖^2 + energy z := by
  simpa only [slot_value, energy] using band_sum (fun n => ‖lift z n‖^2)

theorem energy_split (x : Band → ℂ) : energy x = energy (even x) + energy (odd x) := by
  have h := form_even_odd (diagonal 1)
    (fun i j => by simp only [diagonal, Equiv.apply_eq_iff_eq]) x
  simpa only [diagonal_form, one_mul] using h

def sector (x : Band → ℂ) : ℝ := form centre x - allowance * energy x

theorem lower_identity (z : Fin 719 → ℂ) :
    form lowerForm z = sector (even (lift z)) + sector (odd (lift z)) +
      allowance * (‖lift z p0‖^2 + ‖lift z p1‖^2) := by
  have h : lowerForm = fun i j =>
      compress coeffMatrix centre i j - diagonal allowance i j := by
    unfold centre raw
    rw [compress_gap]
    rfl
  rw [h, form_sub, diagonal_form, form_compress]
  change form centre (lift z) - allowance * energy z = _
  have en := lift_energy z
  rw [energy_split] at en
  rw [form_even_odd centre centre_reflect]
  unfold sector
  linear_combination allowance * en

theorem gap_bound (E : ℤ → ℤ → ℝ) (τ : ℤ → ℝ)
    (hE : ∀ (m : ℤ) (n : Band), m ∈ Icc (-1500 : ℤ) 1500 →
      |E m n - entryMid m n| ≤ entryRadius m n)
    (hτ : ∀ n : Band, |τ n - CvSL138CentredMatrixV1.midpoint
      (CvSL138BoxDataV1.tauBox n)| ≤ radius (CvSL138BoxDataV1.tauBox n))
    (z : Fin 719 → ℂ) :
    sector (even (lift z)) + sector (odd (lift z)) +
      allowance * (‖lift z p0‖^2 + ‖lift z p1‖^2) ≤ form (compressedGap E τ) z :=
  (lower_identity z).symm.le.trans (CvSL138CheckedPairV1.transport E τ hE hτ z)

end
end AEGIS.CvSL138MirrorV1
#print axioms AEGIS.CvSL138MirrorV1.lower_identity
#print axioms AEGIS.CvSL138MirrorV1.gap_bound
