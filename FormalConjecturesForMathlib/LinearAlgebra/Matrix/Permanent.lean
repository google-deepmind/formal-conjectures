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

public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.LinearAlgebra.Matrix.Permanent
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Permanents of matrices with odd entries

Expanding in one column relates the divisibility of permanents in consecutive orders.
For sign matrices the resulting power of two is the bound of
[Kräuter and Seifter](https://doi.org/10.1007/BF02760670).
-/

@[expose] public section

namespace Matrix

variable {R : Type*} [CommSemiring R]

/-- The all-ones matrix of order $n$ has permanent $n!$. -/
theorem permanent_const_one (ι : Type*) [Fintype ι] [DecidableEq ι] :
    (Matrix.of fun _ _ : ι ↦ (1 : R)).permanent = (Fintype.card ι).factorial := by
  simp [permanent, Fintype.card_perm]

/-- Expand along column $j$. Swapping each deleted index with zero enumerates the minor. -/
theorem permanent_expand_column {n : ℕ} (A : Matrix (Fin (n + 1)) (Fin (n + 1)) R)
    (j : Fin (n + 1)) : A.permanent = ∑ i, A i j *
      (A.submatrix (fun k : Fin n ↦ Equiv.swap 0 i k.succ)
        (fun k : Fin n ↦ Equiv.swap 0 j k.succ)).permanent := by
  calc
    _ = (A.submatrix id (Equiv.swap 0 j)).permanent := (permanent_permute_rows _ A).symm
    _ = _ := by
      rw [permanent, Finset.univ_perm_fin_succ, ← Finset.univ_product_univ]
      simp only [Finset.sum_map, Equiv.toEmbedding_apply, Finset.sum_product, Fin.prod_univ_succ,
        Equiv.Perm.decomposeFin_symm_apply_zero, Equiv.Perm.decomposeFin_symm_apply_succ,
        submatrix_apply, id_eq, Equiv.swap_apply_left, permanent, Finset.mul_sum]

local notation "Mat" n:arg => Matrix (Fin n) (Fin n) ℤ

private theorem dvd_sub_of_column {n : ℕ} {d : ℤ}
    (hd : ∀ C : Mat n, (∀ i j, Odd (C i j)) → d ∣ C.permanent)
    {A B : Mat (n + 1)} (hA : ∀ i j, Odd (A i j)) (hB : ∀ i j, Odd (B i j))
    (j : Fin (n + 1)) (h : ∀ i l, l ≠ j → A i l = B i l) :
    2 * d ∣ A.permanent - B.permanent := by
  rw [permanent_expand_column A j, permanent_expand_column B j, ← Finset.sum_sub_distrib]
  refine Finset.dvd_sum fun i _ ↦ ?_
  let r := fun k : Fin n ↦ Equiv.swap 0 i k.succ
  let c := fun k : Fin n ↦ Equiv.swap 0 j k.succ
  have heq : A.submatrix r c = B.submatrix r c := by
    ext k l
    apply h
    simpa [c] using (Equiv.swap 0 j).injective.ne l.succ_ne_zero
  change 2 * d ∣ A i j * (A.submatrix r c).permanent - B i j * (B.submatrix r c).permanent
  rw [← heq, ← sub_mul]
  exact mul_dvd_mul (even_iff_two_dvd.mp ((hA i j).sub_odd (hB i j)))
    (hd _ fun k l ↦ hA (r k) (c l))

/-- If $d$ divides every permanent in order $n$ for matrices with odd entries, replacing the
columns of the all-ones matrix one at a time gives a congruence modulo $2d$ in order $n+1$. -/
theorem two_mul_dvd_permanent_sub_factorial {n : ℕ} {d : ℤ}
    (hd : ∀ C : Mat n, (∀ i j, Odd (C i j)) → d ∣ C.permanent)
    {A : Mat (n + 1)} (hA : ∀ i j, Odd (A i j)) :
    2 * d ∣ A.permanent - (n + 1).factorial := by
  let M (s : Finset (Fin (n + 1))) : Mat (n + 1) := Matrix.of fun i j ↦ if j ∈ s then A i j else 1
  have hM (s) (i j) : Odd (M s i j) := by
    by_cases hj : j ∈ s <;> simp [M, hj, hA i j]
  have h (s) : 2 * d ∣ (M s).permanent - (M ∅).permanent := by
    induction s using Finset.induction_on with
    | empty => simp
    | insert j s _ ih =>
      have hstep := dvd_sub_of_column hd (hM (insert j s)) (hM s) j
        (fun i l hl ↦ by simp [M, hl])
      simpa only [sub_add_sub_cancel] using dvd_add hstep ih
  have h0 : M ∅ = Matrix.of fun _ _ ↦ (1 : ℤ) := by ext; simp [M]
  have h1 : M Finset.univ = A := by ext; simp [M]
  simpa only [h0, h1, permanent_const_one, Fintype.card_fin] using h Finset.univ

private theorem le_factorial_valuation_add_log (n : ℕ) :
    n ≤ padicValNat 2 n.factorial + Nat.log 2 (n + 1) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    by_cases hn : n = 0
    · simp [hn]
    let m := n / 2
    have hm := ih m (Nat.div_lt_self (Nat.pos_of_ne_zero hn) (by decide))
    have hr := Nat.mod_lt n (by decide : 0 < 2)
    have he : 2 * m + n % 2 = n := Nat.div_add_mod n 2
    have hv : padicValNat 2 n.factorial = padicValNat 2 m.factorial + m := by
      conv_lhs => rw [← he]
      rw [padicValNat_factorial_mul_add m hr, padicValNat_factorial_mul]
    by_cases heven : n % 2 = 0
    · have := Nat.log_mono_right (b := 2) (show m + 1 ≤ n + 1 by omega)
      omega
    · have hsucc : n + 1 = (m + 1) * 2 := by omega
      rw [hsucc, Nat.log_mul_base (by decide) (Nat.succ_ne_zero m)]
      change n ≤ padicValNat 2 n.factorial + (Nat.log 2 (m + 1) + 1)
      omega

/-- For any integer matrix with odd entries, $2^{n-\lfloor\log_2(n+1)\rfloor}$ divides
the permanent. -/
theorem two_pow_dvd_permanent_of_odd {n : ℕ} (A : Mat n) (hA : ∀ i j, Odd (A i j)) :
    (2 : ℤ) ^ (n - Nat.log 2 (n + 1)) ∣ A.permanent := by
  induction n with
  | zero => simp
  | succ n ih =>
    let D (m : ℕ) : ℤ := 2 ^ (m - Nat.log 2 (m + 1))
    have hstep : D (n + 1) ∣ 2 * D n := by
      dsimp [D]
      rw [mul_comm, ← pow_succ]
      apply pow_dvd_pow
      have hlog : Nat.log 2 (n + 1) ≤ Nat.log 2 (n + 1 + 1) := Nat.log_mono_right (by omega)
      omega
    have hfac (k : ℕ) : D k ∣ (k.factorial : ℤ) := by
      have h : 2 ^ (k - Nat.log 2 (k + 1)) ∣ k.factorial :=
        (Nat.pow_dvd_iff_le_padicValNat (by decide) (Nat.factorial_ne_zero k)).mpr
          (by have := le_factorial_valuation_add_log k; omega)
      dsimp [D]
      exact_mod_cast h
    have hdiff := hstep.trans (two_mul_dvd_permanent_sub_factorial ih hA)
    simpa using dvd_add hdiff (hfac (n + 1))

end Matrix
