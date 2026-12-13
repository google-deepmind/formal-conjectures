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

import CvSL138MirrorDefectV1
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The two signed coordinate blocks for the L138 matrix

The first 360 coefficients are even. The last 359 are odd.
At the exceptional row for frequency -1 the odd columns have
coefficient -n w(n)/w(1). The eliminated frequency +1 has the
opposite sign there. No orthogonality of the 719 columns is required.
-/
namespace AEGIS.CvSL138MirrorV1
open Finset CvSL138CentredMatrixV1 CvSL138PerturbationV1
noncomputable section
set_option maxRecDepth 10000
set_option maxHeartbeats 1500000

def rev (i : Fin 719) : Fin 719 := ⟨718 - i.val, by omega⟩
def mate (i : Fin 719) : Fin 719 := ⟨min (i.val + 360) 718, by omega⟩
def beta (j : Fin 719) : ℝ :=
  let n := (720 : ℤ) - j.val
  n * frequencyWeight n / frequencyWeight 1

def changeBasis (i j : Fin 719) : ℝ :=
  if i.val < 359 then
    (if j = i then 1 else 0) + (if j = mate i then 1 else 0)
  else if i.val = 359 then
    (if j = i then 1 else 0) - (if 360 ≤ j.val then beta j else 0)
  else
    (if j = rev i then 1 else 0) - (if j = mate (rev i) then 1 else 0)

def mix : (Fin 719 → ℂ) →ₗ[ℂ] (Fin 719 → ℂ) where
  toFun := rowEval changeBasis
  map_add' z w := by
    funext i
    simp only [rowEval, Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c z := by
    funext i
    simp only [rowEval, Pi.smul_apply, smul_eq_mul, RingHom.id_apply, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

theorem pair_entries (z : Fin 719 → ℂ) (i : Fin 719) (hi : i.val < 359) :
    mix z i = z i + z (mate i) ∧ mix z (rev i) = z i - z (mate i) := by
  have h : 359 < (rev i).val := by unfold rev; dsimp; omega
  have hh : rev (rev i) = i := by ext; simp only [rev]; omega
  change rowEval changeBasis z i = _ ∧ rowEval changeBasis z (rev i) = _
  simp only [rowEval, changeBasis, if_pos hi, if_neg (not_lt.mpr h.le), if_neg h.ne',
    hh, Complex.ofReal_add, Complex.ofReal_sub, apply_ite Complex.ofReal,
    Complex.ofReal_one, Complex.ofReal_zero, add_mul, sub_mul, ite_mul,
    zero_mul, one_mul, sum_add_distrib, sum_sub_distrib, sum_ite_eq', mem_univ, if_true, and_self]

theorem mix_bijective : Function.Bijective mix := by
  have hinj : Function.Injective mix := by
    apply (injective_iff_map_eq_zero _).mpr
    intro z hz
    have both (i : Fin 719) (hi : i.val < 359) : z i = 0 ∧ z (mate i) = 0 := by
      have ⟨a,b⟩ := pair_entries z i hi
      rw [hz, Pi.zero_apply] at a b
      constructor
      · exact add_self_eq_zero.mp (by linear_combination -a - b)
      · exact add_self_eq_zero.mp (by linear_combination -a + b)
    have high (j : Fin 719) (hj : 360 ≤ j.val) : z j = 0 := by
      let i : Fin 719 := ⟨j.val - 360, by omega⟩
      have h : mate i = j := by ext; simp only [mate, i]; omega
      exact h ▸ (both i (by simp only [i]; omega)).2
    funext i
    change z i = 0
    rcases lt_trichotomy i.val 359 with h|h|h
    · exact (both i h).1
    · have t : rowEval changeBasis z i = 0 := congrFun hz i
      have he (j : Fin 719) :
          (changeBasis i j : ℂ) * z j = if j = i then z i else 0 := by
        unfold changeBasis
        rw [if_neg (not_lt.mpr h.ge), if_pos h]
        by_cases hj : j = i
        · subst j
          simp [h]
        · by_cases h' : 360 ≤ j.val
          · simp [hj, high j h']
          · simp [hj, h']
      simpa only [rowEval, he, sum_ite_eq', mem_univ, if_true] using t
    · exact high i h
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

end
end AEGIS.CvSL138MirrorV1
#print axioms AEGIS.CvSL138MirrorV1.mix_bijective
