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
module

public import FormalConjecturesUtil
public import FormalConjectures.Wikipedia.ABC

/-!
# Finiteness of Beal counterexamples under the *abc* conjecture

*Reference:* [Wikipedia](https://en.wikipedia.org/wiki/Beal_conjecture)
-/

@[expose] public section

namespace BealConjecture

/--
Assuming the *abc* conjecture, only finitely many distinct triples $(A^x,B^y,C^z)$ satisfy
$A^x+B^y=C^z$ with $A,B,C$ positive, $A,B$ coprime and $x,y,z>2$.

See [Waldschmidt, §3.3](https://webusers.imj-prg.fr/~michel.waldschmidt/articles/pdf/abcLahoreProceedings.pdf)
for the more general Fermat–Catalan bound under *abc*.
-/
@[category research solved, AMS 11]
theorem beal_conjecture.variants.finite_of_abc
    (habc : type_of% ABC.abc.variants.lt_constant_mul) :
    {t : ℕ × ℕ × ℕ | ∃ A B C x y z : ℕ, 0 < A ∧ 0 < B ∧ 0 < C ∧ A.Coprime B ∧
      2 < x ∧ 2 < y ∧ 2 < z ∧ A ^ x + B ^ y = C ^ z ∧ t = (A ^ x, B ^ y, C ^ z)}.Finite := by
  obtain ⟨K, hK⟩ := habc (1 / 12) (by norm_num)
  let d : ℝ := 1 - 11 / 12 * (1 + 1 / 12)
  let M := ⌊|K| ^ d⁻¹⌋₊
  refine (Set.finite_Iic (M, M, M)).subset ?_
  rintro _ ⟨A, B, C, x, y, z, hA, hB, hC, hAB, hx, hy, hz, heq, rfl⟩
  have hp : ({A ^ x, B ^ y, C ^ z} : Set ℕ).Pairwise Nat.Coprime := by
    rw [← heq]
    simp [Set.pairwise_insert_of_symm, Nat.coprime_self_add_right, Nat.coprime_add_self_right]
    exact ⟨fun _ => (hAB.pow x y).symm, fun _ => hAB.pow x y, fun _ => hAB.pow x y⟩
  have hrad : ABC.radical (A ^ x * B ^ y * C ^ z) ≤ A * B * C := by
    have h := Nat.radical_le_self_iff.mpr (show A * B * C ≠ 0 by positivity)
    rw [Nat.radical_eq_prod_primeFactors] at h
    unfold ABC.radical
    simpa (disch := positivity) only [Nat.primeFactors_mul, Nat.primeFactors_pow, id_eq] using h
  have hne : ¬ (x = 3 ∧ y = 3 ∧ z = 3) := by
    rintro ⟨rfl, rfl, rfl⟩
    exact fermatLastTheoremThree A B C hA.ne' hB.ne' hC.ne' heq
  -- Each base raised to the twelfth power is at most (C^z)^4, and one is at most (C^z)^3.
  let e (n : ℕ) := if n = 3 then 4 else 3
  have bound (a n : ℕ) (ha : 0 < a) (hn : 2 < n) (h : a ^ n ≤ C ^ z) :
      a ^ 12 ≤ (C ^ z) ^ e n := by
    refine le_trans ?_ (Nat.pow_le_pow_left h (e n))
    rw [← pow_mul]
    apply Nat.pow_le_pow_right ha
    unfold e
    split <;> omega
  have hr : ABC.radical (A ^ x * B ^ y * C ^ z) ^ 12 ≤ (C ^ z) ^ 11 := by
    refine (Nat.pow_le_pow_left hrad 12).trans ?_
    rw [mul_pow, mul_pow]
    refine (Nat.mul_le_mul (Nat.mul_le_mul (bound A x hA hx (by omega))
      (bound B y hB hy (by omega))) (bound C z hC hz le_rfl)).trans ?_
    rw [← pow_add, ← pow_add]
    apply Nat.pow_le_pow_right (by positivity)
    unfold e
    split_ifs <;> omega
  have hpos : (0 : ℝ) < (C ^ z : ℕ) := by positivity
  have hr' : (ABC.radical (A ^ x * B ^ y * C ^ z) : ℝ) ≤ (C ^ z : ℕ) ^ (11 / 12 : ℝ) := by
    rw [div_eq_mul_inv, Real.rpow_mul hpos.le,
      Real.le_rpow_inv_iff_of_pos (by positivity) (by positivity) (by norm_num)]
    norm_cast
  have hc : C ^ z ≤ M := by
    apply Nat.le_floor
    rw [Real.le_rpow_inv_iff_of_pos hpos.le (abs_nonneg K) (by unfold d; norm_num)]
    unfold d
    rw [Real.rpow_sub hpos, Real.rpow_one, Real.rpow_mul hpos.le, div_le_iff₀ (by positivity)]
    refine (hK _ _ _ (by positivity) (by positivity) (by positivity) hp heq).le.trans ?_
    exact mul_le_mul (le_abs_self _) (Real.rpow_le_rpow (by positivity) hr' (by norm_num))
      (by positivity) (abs_nonneg _)
  change A ^ x ≤ M ∧ B ^ y ≤ M ∧ C ^ z ≤ M
  omega

end BealConjecture
