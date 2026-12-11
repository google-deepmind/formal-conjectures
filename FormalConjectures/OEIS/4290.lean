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

/-!
# Least positive multiple of $n$ in base 10 with digits 0 and 1

Least positive multiple of $n$ that when written in base 10 uses only 0's and 1's.

*References:*
- [A004290](https://oeis.org/A004290)
-/

@[expose] public section

namespace OeisA4290

/-- Least positive multiple of $n$ using only 0's and 1's in base 10. -/
noncomputable def a (n : ℕ) : ℕ :=
  sInf { m : ℕ | 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 }

/-- The decimal repunit with the given number of digits. -/
private def ones : ℕ → ℕ
  | 0 => 0
  | k + 1 => 1 + 10 * ones k

/-- Concatenating two strings of ones corresponds to a shifted sum. -/
@[category API, AMS 11]
private theorem ones_add (i j : ℕ) : ones (i + j) = ones i + 10 ^ i * ones j := by
  induction i with
  | zero => simp [ones]
  | succ i ih =>
    rw [Nat.succ_add, ones, ih, ones, pow_succ']
    ring

/-- The repunit with a given length is smaller than the next power of ten. -/
@[category API, AMS 11]
private theorem ones_lt_pow (k : ℕ) : ones k < 10 ^ k := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [ones, pow_succ']
    omega

/-- The decimal digits of a repunit are all ones. -/
@[category API, AMS 11]
private theorem ones_digits (k : ℕ) : Nat.digits 10 (ones k) = List.replicate k 1 := by
  induction k with
  | zero => simp [ones]
  | succ k ih =>
    rw [ones, Nat.digits_add 10 (by decide) 1 (ones k) (by decide) (Or.inl (by decide)),
      ih, List.replicate_succ]

/-- A positive modulus has a positive multiple with only binary decimal digits
and at most as many digits as the modulus. -/
@[category API, AMS 11]
theorem exists_multiple_lt_pow (n : ℕ) (hn : 0 < n) :
    ∃ m < 10 ^ n, 0 < m ∧ n ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := by
  let f (i : Fin (n + 1)) : Fin n := ⟨ones i % n, Nat.mod_lt _ hn⟩
  obtain ⟨i, j, hij, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt f (by simp)
  wlog hlt : i < j generalizing i j
  · exact this j i hij.symm heq.symm (lt_of_le_of_ne (le_of_not_gt hlt) hij.symm)
  let k : ℕ := (j : ℕ) - i
  have hk : 0 < k := Nat.sub_pos_of_lt hlt
  have hsum : (i : ℕ) + k = j := Nat.add_sub_of_le hlt.le
  have hrep : ones j = ones i + 10 ^ (i : ℕ) * ones k := by rw [← hsum, ones_add]
  have hpos : 0 < ones k := by
    obtain ⟨l, hl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    simp [hl, ones]
  have hmod : ones i ≡ ones j [MOD n] := congrArg Fin.val heq
  have hle : ones i ≤ ones j := by rw [hrep]; exact Nat.le_add_right _ _
  have hdvd : n ∣ 10 ^ (i : ℕ) * ones k := by
    simpa [hrep] using (Nat.modEq_iff_dvd' hle).mp hmod
  refine ⟨10 ^ (i : ℕ) * ones k, ?_, by positivity, hdvd, ?_⟩
  · calc
      _ < 10 ^ (i : ℕ) * 10 ^ k :=
        Nat.mul_lt_mul_of_pos_left (ones_lt_pow k) (by positivity)
      _ = 10 ^ (j : ℕ) := by rw [← pow_add, hsum]
      _ ≤ 10 ^ n := Nat.pow_le_pow_right (by decide) (by omega)
  · intro d hd
    rw [Nat.digits_base_pow_mul (by decide) hpos, ones_digits, List.mem_append] at hd
    rcases hd with hd | hd
    · exact Or.inl (List.eq_of_mem_replicate hd)
    · exact Or.inr (List.eq_of_mem_replicate hd)

/-- The least positive multiple using only binary decimal digits is below $10^n$. -/
@[category API, AMS 11]
theorem a_lt_pow (n : ℕ) (hn : 0 < n) : a n < 10 ^ n := by
  obtain ⟨m, hm, hmem⟩ := exists_multiple_lt_pow n hn
  exact (Nat.sInf_le hmem).trans_lt hm


@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by
  dsimp [a]
  have h_empty : { m : ℕ | 0 < m ∧ 0 ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 } = ∅ := by
    ext m
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro hm h0dvd
    have hm0 : m = 0 := Nat.eq_zero_of_zero_dvd h0dvd
    omega
  rw [h_empty, Nat.sInf_empty]

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  dsimp [a]
  have h_least : IsLeast { m : ℕ | 0 < m ∧ 1 ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 } 1 := by
    refine ⟨⟨by decide, dvd_rfl, ?_⟩, fun m hm ↦ hm.1⟩
    intro d hd
    rw [Nat.digits_def' (by decide) (by decide), show (1 / 10 : ℕ) = 0 by rfl,
      Nat.digits_zero] at hd
    simp only [show 1 % 10 = 1 by rfl, List.mem_singleton] at hd
    subst hd
    exact Or.inr rfl
  exact h_least.csInf_eq

@[category test, AMS 11]
theorem a_2 : a 2 = 10 := by
  dsimp [a]
  have h_least : IsLeast { m : ℕ | 0 < m ∧ 2 ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 } 10 := by
    refine ⟨⟨by decide, by decide, ?_⟩, ?_⟩
    · intro d hd
      have h10 : (10 : ℕ) = 10 ^ 1 * 1 := by rfl
      nth_rw 2 [h10] at hd
      rw [Nat.digits_base_pow_mul (b := 10) (k := 1) (m := 1) (by decide) (by decide),
          Nat.digits_of_lt 10 1 (by decide) (by decide)] at hd
      simp only [List.replicate_one, List.singleton_append, List.mem_cons,
        List.not_mem_nil, or_false] at hd
      exact hd
    · intro m hm
      by_contra! hlt
      have hm_pos : 0 < m := hm.1
      have h2dvd : 2 ∣ m := hm.2.1
      have hd : ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 := hm.2.2
      interval_cases m
      · revert h2dvd; decide
      · have hm_d : Nat.digits 10 2 = [2] := Nat.digits_of_lt 10 2 (by decide) (by decide)
        have h_mem : 2 ∈ Nat.digits 10 2 := by rw [hm_d]; exact List.Mem.head []
        have := hd 2 h_mem; omega
      · have hm_d : Nat.digits 10 3 = [3] := Nat.digits_of_lt 10 3 (by decide) (by decide)
        have h_mem : 3 ∈ Nat.digits 10 3 := by rw [hm_d]; exact List.Mem.head []
        have := hd 3 h_mem; omega
      · have hm_d : Nat.digits 10 4 = [4] := Nat.digits_of_lt 10 4 (by decide) (by decide)
        have h_mem : 4 ∈ Nat.digits 10 4 := by rw [hm_d]; exact List.Mem.head []
        have := hd 4 h_mem; omega
      · have hm_d : Nat.digits 10 5 = [5] := Nat.digits_of_lt 10 5 (by decide) (by decide)
        have h_mem : 5 ∈ Nat.digits 10 5 := by rw [hm_d]; exact List.Mem.head []
        have := hd 5 h_mem; omega
      · have hm_d : Nat.digits 10 6 = [6] := Nat.digits_of_lt 10 6 (by decide) (by decide)
        have h_mem : 6 ∈ Nat.digits 10 6 := by rw [hm_d]; exact List.Mem.head []
        have := hd 6 h_mem; omega
      · have hm_d : Nat.digits 10 7 = [7] := Nat.digits_of_lt 10 7 (by decide) (by decide)
        have h_mem : 7 ∈ Nat.digits 10 7 := by rw [hm_d]; exact List.Mem.head []
        have := hd 7 h_mem; omega
      · have hm_d : Nat.digits 10 8 = [8] := Nat.digits_of_lt 10 8 (by decide) (by decide)
        have h_mem : 8 ∈ Nat.digits 10 8 := by rw [hm_d]; exact List.Mem.head []
        have := hd 8 h_mem; omega
      · have hm_d : Nat.digits 10 9 = [9] := Nat.digits_of_lt 10 9 (by decide) (by decide)
        have h_mem : 9 ∈ Nat.digits 10 9 := by rw [hm_d]; exact List.Mem.head []
        have := hd 9 h_mem; omega
  exact h_least.csInf_eq

/-- $a(10^k) = 10^k$ for all $k$. -/
@[category textbook, AMS 11]
theorem a_ten_pow (k : ℕ) : a (10 ^ k) = 10 ^ k := by
  dsimp [a]
  have h_least : IsLeast { m : ℕ | 0 < m ∧ 10 ^ k ∣ m ∧ ∀ d ∈ Nat.digits 10 m, d = 0 ∨ d = 1 } (10 ^ k) := by
    refine ⟨⟨Nat.pow_pos (by decide), dvd_rfl, ?_⟩, fun m hm ↦ Nat.le_of_dvd hm.1 hm.2.1⟩
    intro d hd
    have h10k : 10 ^ k = 10 ^ k * 1 := by rw [mul_one]
    rw [h10k, Nat.digits_base_pow_mul (b := 10) (k := k) (m := 1) (by decide) (by decide),
        Nat.digits_of_lt 10 1 (by decide) (by decide)] at hd
    simp only [List.mem_append, List.mem_replicate, List.mem_singleton] at hd
    rcases hd with ⟨-, rfl⟩ | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  exact h_least.csInf_eq

/--
It is known that $a(10^k - 1) = (10^{9k} - 1) / 9$ for all $k$.
Is $a(n) < a(10^k - 1)$ for all $n < 10^k - 1$?
- David Radcliffe, Aug 01 2025
-/
@[category research open, AMS 11]
theorem conjecture (k : ℕ) :
    ∀ n < 10 ^ k - 1, a n < a (10 ^ k - 1) := by
  sorry

end OeisA4290
