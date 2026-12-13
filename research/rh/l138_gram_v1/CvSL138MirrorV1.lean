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
import CvSL138CentreReflectionV1

/-!
# Reflection on the full L138 band

The two pivots removed by CvSL138FrequencyBasisV1 are 0 and 1. Work before
compression so the reflection n ↦ -n preserves the domain. The two normalized
near rows have opposite parity. Their Gram matrices both preserve reflection.
-/

namespace AEGIS.CvSL138MirrorV1

open Finset CvSL138CentredMatrixV1 CvSL138GramFormV1 CvSL138GapBoundV1
open CvSL138FrequencyBasisV1 CvSL138BoxDataV1 CvSL138PerturbationV1
open CvSL138CentreReflectionV1 (reflect)
open scoped ComplexConjugate

noncomputable section
set_option maxRecDepth 8000
set_option maxHeartbeats 800000

def back : Equiv.Perm Band where
  toFun := reflect
  invFun := reflect
  left_inv n := Subtype.ext (neg_neg n.val)
  right_inv n := Subtype.ext (neg_neg n.val)

@[simp] theorem back_val (n : Band) : (back n).val = -n.val := rfl

@[simp] theorem back_back (n : Band) : back (back n) = n := back.left_inv n

def outside : Equiv.Perm Far where
  toFun m := ⟨-m.val, by
    have h := m.property
    simp only [mem_sdiff, mem_Icc, modes] at h ⊢
    omega⟩
  invFun m := ⟨-m.val, by
    have h := m.property
    simp only [mem_sdiff, mem_Icc, modes] at h ⊢
    omega⟩
  left_inv n := Subtype.ext (neg_neg n.val)
  right_inv n := Subtype.ext (neg_neg n.val)

theorem weight_neg (n : ℤ) : frequencyWeight (-n) = frequencyWeight n := by
  simp only [frequencyWeight, Int.cast_neg, mul_neg, neg_div, neg_sq]

theorem tau_neg (n : ℤ) : CvSL138CentredMatrixV1.midpoint (tauBox (-n)) = -CvSL138CentredMatrixV1.midpoint (tauBox n) := by
  rcases lt_trichotomy n 0 with h|h|h
  · simp only [tauBox, Int.natAbs_neg, if_pos h, if_neg (not_lt.mpr (neg_nonneg.mpr h.le)),
      CvSL138CentredMatrixV1.midpoint, Int.cast_neg]
    ring
  · subst n
    have he : tauBox 0 = (0,0) := by decide +kernel
    simp [he, CvSL138CentredMatrixV1.midpoint]
  · simp only [tauBox, Int.natAbs_neg, if_neg (not_lt.mpr h.le), if_pos (neg_lt_zero.mpr h),
      CvSL138CentredMatrixV1.midpoint, Int.cast_neg]
    ring

theorem mid_reflect (n m : ℤ) : entryMid (-n) (-m) = entryMid n m := by
  simp only [entryMid, neg_inj, diagonalBox, Int.natAbs_neg, tau_neg, Int.cast_neg]
  split
  · rfl
  · rw [show -(n : ℝ) - -m = -((n : ℝ) - m) by ring, div_neg]
    ring

theorem tail_reflect (n m : ℤ) : tailGram (-n) (-m) = tailGram n m := by
  simp only [tailGram, neg_inj, Int.cast_neg, sub_neg_eq_add, ← sub_eq_add_neg]
  split
  · ring
  · rw [show -(n : ℝ) + m = -((n : ℝ) - m) by ring, div_neg]
    ring

theorem unit_reflect (b : Bool) (n : Band) :
    unitComplement b (back n) = if b then -unitComplement b n else unitComplement b n := by
  cases b <;> simp only [unitComplement, complement, back_val, weight_neg,
    Bool.false_eq_true, if_false, if_true, Int.cast_neg, neg_mul, neg_div]

def raw (E : ℤ → ℤ → ℝ) (t : ℤ → ℝ) : Band → Band → ℝ :=
  gap (fun n m => E n m) (CvSL138CentredTransferV1.nearOf E)
    (CvSL138CentredTransferV1.farOf E) (tail (fun n m => tailGram n m) (fun n => t n) c₁ c₀)

theorem raw_reflect (E : ℤ → ℤ → ℝ) (t : ℤ → ℝ)
    (hE : ∀ n m, E (-n) (-m) = E n m) (ht : ∀ n, t (-n) = -t n)
    (i j : Band) : raw E t (back i) (back j) = raw E t i j := by
  let N := CvSL138CentredTransferV1.nearOf E
  let F := CvSL138CentredTransferV1.farOf E
  have hn (b : Bool) (k : Band) : N b (back k) = if b then -N b k else N b k := by
    unfold N CvSL138CentredTransferV1.nearOf
    rw [← Equiv.sum_comp back (fun m : Band =>
      unitComplement b m * (2 * Real.pi * E m (back k)))]
    cases b <;> simp only [back_val, unit_reflect, hE, if_true, Bool.false_eq_true,
      if_false, neg_mul, sum_neg_distrib]
  have gn : gram N (back i) (back j) = gram N i j := by
    unfold gram
    exact sum_congr rfl fun b _ => by rw [hn, hn]; cases b <;> simp
  have gf : gram F (back i) (back j) = gram F i j := by
    unfold gram
    rw [← Equiv.sum_comp outside (fun m => F m (back i) * F m (back j))]
    refine sum_congr rfl fun m _ => ?_
    change 2 * Real.pi * E (-m.val) (-i.val) * (2 * Real.pi * E (-m.val) (-j.val)) = _
    rw [hE, hE]
    rfl
  unfold raw gap
  rw [gn, gf]
  simp only [tail, back_val, hE, ht, tail_reflect, mul_neg, neg_mul, neg_neg]
  rfl

def centre : Band → Band → ℝ := raw entryMid (fun n => CvSL138CentredMatrixV1.midpoint (tauBox n))

theorem centre_reflect (i j : Band) : centre (back i) (back j) = centre i j :=
  raw_reflect _ _ mid_reflect tau_neg i j

end
end AEGIS.CvSL138MirrorV1

#print axioms AEGIS.CvSL138MirrorV1.raw_reflect
#print axioms AEGIS.CvSL138MirrorV1.centre_reflect
