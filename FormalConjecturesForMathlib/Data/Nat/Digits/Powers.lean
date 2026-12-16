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

public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Data.Fintype.Pigeonhole
public import Mathlib.Data.Nat.Digits.Defs
public import Mathlib.Data.Nat.Digits.Lemmas
public import Mathlib.NumberTheory.Real.Irrational
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity

@[expose] public section

namespace Nat

/--
Appending a remainder `r < b ^ M` below `b ^ M * s` preserves the base-`b` digits of `s`
as a suffix (most-significant digits) of `Nat.digits b (r + b ^ M * s)`.
-/
theorem digits_isSuffix_add_mul_pow {b M s r : ℕ} (hb : 2 ≤ b) (hs : 0 < s) (hr : r < b ^ M) :
    Nat.digits b s <:+ Nat.digits b (r + b ^ M * s) := by
  induction M generalizing r with
  | zero =>
    have hr0 : r = 0 := by simpa using hr
    subst hr0
    simp
  | succ M ih =>
    have hb_pos : 0 < b := by omega
    have hpos : 0 < r + b ^ (M + 1) * s := by
      have hbp : 0 < b ^ (M + 1) := pow_pos hb_pos _
      exact Nat.add_pos_right r (Nat.mul_pos hbp hs)
    have hdiv : (r + b ^ (M + 1) * s) / b = r / b + b ^ M * s := by
      rw [pow_succ', mul_assoc, Nat.add_mul_div_left _ _ hb_pos]
    have hr' : r / b < b ^ M := by
      rw [pow_succ'] at hr
      exact Nat.div_lt_of_lt_mul hr
    rw [Nat.digits_def' (by omega) hpos, hdiv]
    exact (ih hr').trans (List.suffix_cons _ _)

/--
For any positive irrational real number `α` and any `ε > 0`, there exist positive `e : ℕ`
and `M : ℕ` such that `0 < e * α - M < ε`.
-/
theorem exists_pos_nat_mul_sub_nat_lt {α ε : ℝ} (hα : 0 < α) (hirr : Irrational α)
    (hε : 0 < ε) :
    ∃ e M : ℕ, 0 < e ∧ 0 < (e : ℝ) * α - (M : ℝ) ∧ (e : ℝ) * α - (M : ℝ) < ε := by
  set ε' : ℝ := min ε (1 / 2)
  have hε'_pos : 0 < ε' := lt_min hε (by norm_num)
  have hε'_le : ε' ≤ ε := min_le_left _ _
  have hε'_half : ε' ≤ 1 / 2 := min_le_right _ _
  set N : ℕ := ⌈1 / ε'⌉₊ + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hN_real_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN_pos
  have hN_gt : 1 / ε' < (N : ℝ) := by
    have hle : 1 / ε' ≤ (⌈1 / ε'⌉₊ : ℝ) := Nat.le_ceil _
    have hlt : (⌈1 / ε'⌉₊ : ℝ) < (N : ℝ) := by
      simp only [N, Nat.cast_add, Nat.cast_one]
      linarith
    exact lt_of_le_of_lt hle hlt
  have h_invN : 1 / (N : ℝ) < ε' := by
    rw [div_lt_iff₀ hN_real_pos]
    have h := (div_lt_iff₀ hε'_pos).mp hN_gt
    linarith
  let bucket : Fin (N + 1) → Fin N := fun k =>
    ⟨⌊(N : ℝ) * Int.fract ((k.val : ℝ) * α)⌋₊, by
      have hnonneg : 0 ≤ (N : ℝ) * Int.fract ((k.val : ℝ) * α) :=
        mul_nonneg (le_of_lt hN_real_pos) (Int.fract_nonneg _)
      have hlt : (N : ℝ) * Int.fract ((k.val : ℝ) * α) < (N : ℝ) := by
        simpa using mul_lt_mul_of_pos_left (Int.fract_lt_one ((k.val : ℝ) * α)) hN_real_pos
      exact (Nat.floor_lt hnonneg).mpr hlt⟩
  have hcard : Fintype.card (Fin N) < Fintype.card (Fin (N + 1)) := by simp
  obtain ⟨k₁, k₂, hne, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  have hval_ne : k₁.val ≠ k₂.val := fun h => hne (Fin.ext h)
  have ⟨i, j, hij, hfeq⟩ : ∃ i j : ℕ, i < j ∧
      ⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊ = ⌊(N : ℝ) * Int.fract ((j : ℝ) * α)⌋₊ := by
    rcases lt_or_gt_of_ne hval_ne with hlt | hgt
    · exact ⟨k₁.val, k₂.val, hlt, congrArg Fin.val hbeq⟩
    · exact ⟨k₂.val, k₁.val, hgt, (congrArg Fin.val hbeq).symm⟩
  set q : ℕ := ⌊(N : ℝ) * Int.fract ((i : ℝ) * α)⌋₊
  have hi_lo : (q : ℝ) ≤ (N : ℝ) * Int.fract ((i : ℝ) * α) :=
    Nat.floor_le (mul_nonneg (le_of_lt hN_real_pos) (Int.fract_nonneg _))
  have hi_hi : (N : ℝ) * Int.fract ((i : ℝ) * α) < (q : ℝ) + 1 := Nat.lt_floor_add_one _
  have hj_lo : (q : ℝ) ≤ (N : ℝ) * Int.fract ((j : ℝ) * α) := by
    rw [hfeq]
    exact Nat.floor_le (mul_nonneg (le_of_lt hN_real_pos) (Int.fract_nonneg _))
  have hj_hi : (N : ℝ) * Int.fract ((j : ℝ) * α) < (q : ℝ) + 1 := by
    rw [hfeq]
    exact Nat.lt_floor_add_one _
  set d : ℕ := j - i
  have hd_pos : 0 < d := Nat.sub_pos_of_lt hij
  set m_int : ℤ := ⌊(j : ℝ) * α⌋ - ⌊(i : ℝ) * α⌋
  set y : ℝ := Int.fract ((j : ℝ) * α) - Int.fract ((i : ℝ) * α)
  have hy_eq : (d : ℝ) * α - (m_int : ℝ) = y := by
    have hd_cast : (d : ℝ) = (j : ℝ) - (i : ℝ) := Nat.cast_sub (le_of_lt hij)
    simp only [y, m_int, Int.fract, Int.cast_sub, hd_cast]
    ring
  have hNy_lt : (N : ℝ) * y < 1 := by
    have : (N : ℝ) * y = (N : ℝ) * Int.fract ((j : ℝ) * α) - (N : ℝ) * Int.fract ((i : ℝ) * α) := by
      simp only [y]; ring
    linarith
  have hNy_gt : -1 < (N : ℝ) * y := by
    have : (N : ℝ) * y = (N : ℝ) * Int.fract ((j : ℝ) * α) - (N : ℝ) * Int.fract ((i : ℝ) * α) := by
      simp only [y]; ring
    linarith
  have hy_lt : y < ε' := by
    have h1 : y < 1 / (N : ℝ) := (lt_div_iff₀ hN_real_pos).mpr (by linarith)
    exact lt_trans h1 h_invN
  have hy_gt : -ε' < y := by
    have h1 : -(1 / (N : ℝ)) < y := by
      rw [← neg_div, div_lt_iff₀ hN_real_pos]
      linarith
    linarith
  have hy_ne : y ≠ 0 := by
    intro hy0
    have hrat : α = ((m_int : ℚ) / (d : ℚ) : ℚ) := by
      have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hd_pos)
      push_cast
      rw [eq_div_iff hd_ne]
      linarith
    exact hirr ⟨(m_int : ℚ) / (d : ℚ), hrat.symm⟩
  rcases lt_or_gt_of_ne hy_ne with hy_neg | hy_pos
  · -- Negative case: `δ = -y ∈ (0, ε')`, multiply by `t = ⌊1 / δ⌋₊`
    set δ : ℝ := -y
    have hδ_pos : 0 < δ := neg_pos.mpr hy_neg
    have hδ_lt : δ < ε' := by linarith
    have hδ_half : δ < 1 / 2 := lt_of_lt_of_le hδ_lt hε'_half
    set t : ℕ := ⌊1 / δ⌋₊
    have ht_ge : 1 ≤ t := by
      apply Nat.le_floor
      rw [Nat.cast_one, one_le_div hδ_pos]
      linarith
    have ht_pos : 0 < t := lt_of_lt_of_le Nat.zero_lt_one ht_ge
    have htδ_le : (t : ℝ) * δ ≤ 1 := by
      have := Nat.floor_le (div_nonneg zero_le_one (le_of_lt hδ_pos))
      exact (le_div_iff₀ hδ_pos).mp this
    have htδ_lt : (t : ℝ) * δ < 1 := by
      apply lt_of_le_of_ne htδ_le
      intro heq
      set e : ℕ := t * d
      have he_pos : 0 < e := Nat.mul_pos ht_pos hd_pos
      have he_ne : (e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt he_pos)
      have hmul : (e : ℝ) * α = (((t : ℤ) * m_int - 1 : ℤ) : ℝ) := by
        have h1 : (d : ℝ) * α = (m_int : ℝ) - δ := by linarith
        calc
          (e : ℝ) * α = (t : ℝ) * ((d : ℝ) * α) := by push_cast [e]; ring
          _ = (t : ℝ) * ((m_int : ℝ) - δ) := by rw [h1]
          _ = (t : ℝ) * (m_int : ℝ) - (t : ℝ) * δ := by ring
          _ = (t : ℝ) * (m_int : ℝ) - 1 := by rw [heq]
          _ = (((t : ℤ) * m_int - 1 : ℤ) : ℝ) := by push_cast; ring
      have hrat : α = ((((t : ℤ) * m_int - 1 : ℤ) : ℚ) / (e : ℚ) : ℚ) := by
        push_cast at hmul ⊢
        rw [eq_div_iff he_ne]
        linarith
      exact hirr ⟨(((t : ℤ) * m_int - 1 : ℤ) : ℚ) / (e : ℚ), hrat.symm⟩
    have h_one_lt : 1 < ((t : ℝ) + 1) * δ := by
      have := Nat.lt_floor_add_one (1 / δ)
      exact (div_lt_iff₀ hδ_pos).mp this
    set e : ℕ := t * d
    set M_int : ℤ := (t : ℤ) * m_int - 1
    have he_pos : 0 < e := Nat.mul_pos ht_pos hd_pos
    have hdiff : (e : ℝ) * α - (M_int : ℝ) = 1 - (t : ℝ) * δ := by
      have h1 : (d : ℝ) * α = (m_int : ℝ) - δ := by linarith
      calc
        (e : ℝ) * α - (M_int : ℝ) = (t : ℝ) * ((d : ℝ) * α) - ((t : ℝ) * (m_int : ℝ) - 1) := by
          push_cast [e, M_int]; ring
        _ = (t : ℝ) * ((m_int : ℝ) - δ) - ((t : ℝ) * (m_int : ℝ) - 1) := by rw [h1]
        _ = 1 - (t : ℝ) * δ := by ring
    have hdiff_pos : 0 < (e : ℝ) * α - (M_int : ℝ) := by linarith
    have hdiff_lt : (e : ℝ) * α - (M_int : ℝ) < ε' := by linarith
    have hM_nonneg : 0 ≤ M_int := by
      have h1 : (-1 : ℝ) < (M_int : ℝ) := by
        have : 0 < (e : ℝ) * α := mul_pos (Nat.cast_pos.mpr he_pos) hα
        linarith
      have h2 : (-1 : ℤ) < M_int := by exact_mod_cast h1
      omega
    have hM_cast : (M_int.toNat : ℝ) = (M_int : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hM_nonneg
    refine ⟨e, M_int.toNat, he_pos, ?_, ?_⟩
    · rw [hM_cast]; exact hdiff_pos
    · rw [hM_cast]; exact lt_of_lt_of_le hdiff_lt hε'_le
  · -- Positive case: `y ∈ (0, ε')` directly
    have hm_nonneg : 0 ≤ m_int := by
      have h1 : (-1 : ℝ) < (m_int : ℝ) := by
        have : 0 < (d : ℝ) * α := mul_pos (Nat.cast_pos.mpr hd_pos) hα
        linarith
      have h2 : (-1 : ℤ) < m_int := by exact_mod_cast h1
      omega
    have hm_cast : (m_int.toNat : ℝ) = (m_int : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hm_nonneg
    refine ⟨d, m_int.toNat, hd_pos, ?_, ?_⟩
    · rw [hm_cast]; linarith
    · rw [hm_cast]; linarith

/--
If `a > 1`, `b > 1`, and no positive power of `a` equals a power of `b`, then
`Real.log a / Real.log b` is irrational.
-/
theorem irrational_log_div_log_of_pow_ne {a b : ℕ} (ha : 1 < a) (hb : 1 < b)
    (hne : ∀ p q : ℕ, 0 < q → a ^ q ≠ b ^ p) :
    Irrational (Real.log (a : ℝ) / Real.log (b : ℝ)) := by
  intro ⟨r, hr⟩
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast ha)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast hb)
  have hr_pos : (0 : ℝ) < (r : ℝ) := by rw [hr]; exact _root_.div_pos hloga hlogb
  have hr_qpos : (0 : ℚ) < r := by exact_mod_cast hr_pos
  have hnum_pos : 0 < r.num := Rat.num_pos.mpr hr_qpos
  have hden_pos : 0 < r.den := r.pos
  have hrat_eq : (r : ℝ) = (r.num.toNat : ℝ) / (r.den : ℝ) := by
    rw [Rat.cast_def]
    congr 1
    exact_mod_cast (Int.toNat_of_nonneg (le_of_lt hnum_pos)).symm
  have hmul : (r.den : ℝ) * Real.log (a : ℝ) = (r.num.toNat : ℝ) * Real.log (b : ℝ) := by
    have hden_ne : (r.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hden_pos)
    have hlogb_ne : Real.log (b : ℝ) ≠ 0 := ne_of_gt hlogb
    have h1 : (r.num.toNat : ℝ) / (r.den : ℝ) = Real.log (a : ℝ) / Real.log (b : ℝ) := by
      rw [← hrat_eq, hr]
    field_simp [hden_ne, hlogb_ne] at h1
    linarith
  have hlog_eq : Real.log ((a ^ r.den : ℕ) : ℝ) = Real.log ((b ^ r.num.toNat : ℕ) : ℝ) := by
    push_cast
    rw [Real.log_pow, Real.log_pow]
    exact hmul
  have ha_pow_pos : (0 : ℝ) < ((a ^ r.den : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < a) r.den
  have hb_pow_pos : (0 : ℝ) < ((b ^ r.num.toNat : ℕ) : ℝ) := by
    exact_mod_cast pow_pos (by omega : 0 < b) r.num.toNat
  have hpow_real : ((a ^ r.den : ℕ) : ℝ) = ((b ^ r.num.toNat : ℕ) : ℝ) :=
    Real.log_injOn_pos ha_pow_pos hb_pow_pos hlog_eq
  exact hne r.num.toNat r.den hden_pos (by exact_mod_cast hpow_real)

/--
If `Real.log a / Real.log b` is irrational (`a > 1`, `b ≥ 2`), then for every positive `s`,
there exists `e > 0` such that the base-`b` digits of `s` appear as a suffix (and hence
contiguous infix) of the base-`b` digits of `s * a ^ e`.
-/
theorem exists_digits_isSuffix_mul_pow {a b s : ℕ} (ha : 1 < a) (hb : 2 ≤ b) (hs : 0 < s)
    (hlog : Irrational (Real.log (a : ℝ) / Real.log (b : ℝ))) :
    ∃ e : ℕ, 0 < e ∧ Nat.digits b s <:+ Nat.digits b (s * a ^ e) := by
  have hloga : 0 < Real.log (a : ℝ) := Real.log_pos (by exact_mod_cast ha)
  have hlogb : 0 < Real.log (b : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < b by omega))
  have hs_real : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hα_pos : 0 < Real.log (a : ℝ) / Real.log (b : ℝ) := _root_.div_pos hloga hlogb
  have h1s_gt : (1 : ℝ) < 1 + 1 / (s : ℝ) := by
    have : 0 < 1 / (s : ℝ) := _root_.div_pos zero_lt_one hs_real
    linarith
  have hε_pos : 0 < Real.log (1 + 1 / (s : ℝ)) / Real.log (b : ℝ) :=
    _root_.div_pos (Real.log_pos h1s_gt) hlogb
  obtain ⟨e, M, he, hlo, hhi⟩ := exists_pos_nat_mul_sub_nat_lt hα_pos hlog hε_pos
  have hlog_lo : (M : ℝ) * Real.log (b : ℝ) < (e : ℝ) * Real.log (a : ℝ) := by
    have := mul_lt_mul_of_pos_right hlo hlogb
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlogb), zero_mul] at this
    linarith
  have hlog_hi : (e : ℝ) * Real.log (a : ℝ) < (M : ℝ) * Real.log (b : ℝ) + Real.log (1 + 1 / (s : ℝ)) := by
    have := mul_lt_mul_of_pos_right hhi hlogb
    rw [sub_mul, mul_assoc, div_mul_cancel₀ _ (ne_of_gt hlogb),
      div_mul_cancel₀ _ (ne_of_gt hlogb)] at this
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by exact_mod_cast (show 0 < a by omega)
  have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (show 0 < b by omega)
  have hpow_lo : (b : ℝ) ^ M < (a : ℝ) ^ e := by
    have hexp := Real.exp_lt_exp.mpr hlog_lo
    rw [← Real.log_pow, ← Real.log_pow,
      Real.exp_log (pow_pos hb_pos M), Real.exp_log (pow_pos ha_pos e)] at hexp
    exact hexp
  have hpow_hi : (a : ℝ) ^ e < (b : ℝ) ^ M * (1 + 1 / (s : ℝ)) := by
    have hexp := Real.exp_lt_exp.mpr hlog_hi
    rw [Real.exp_add, ← Real.log_pow, ← Real.log_pow,
      Real.exp_log (pow_pos ha_pos e), Real.exp_log (pow_pos hb_pos M),
      Real.exp_log (by linarith)] at hexp
    exact hexp
  have hmul_lo : ((s * b ^ M : ℕ) : ℝ) < ((s * a ^ e : ℕ) : ℝ) := by
    push_cast
    exact mul_lt_mul_of_pos_left hpow_lo hs_real
  have hmul_hi : ((s * a ^ e : ℕ) : ℝ) < (((s + 1) * b ^ M : ℕ) : ℝ) := by
    have h1 := mul_lt_mul_of_pos_left hpow_hi hs_real
    have h2 : (s : ℝ) * ((b : ℝ) ^ M * (1 + 1 / (s : ℝ))) = ((s : ℝ) + 1) * (b : ℝ) ^ M := by
      have hs_ne : (s : ℝ) ≠ 0 := ne_of_gt hs_real
      field_simp [hs_ne]
    push_cast
    linarith
  have hnat_lo : s * b ^ M ≤ s * a ^ e := le_of_lt (by exact_mod_cast hmul_lo)
  have hnat_hi : s * a ^ e < (s + 1) * b ^ M := by exact_mod_cast hmul_hi
  set r : ℕ := s * a ^ e - s * b ^ M
  have hr_lt : r < b ^ M := by
    have h1 : s * b ^ M + r = s * a ^ e := Nat.add_sub_of_le hnat_lo
    have h2 : (s + 1) * b ^ M = s * b ^ M + b ^ M := by ring
    omega
  have heq : r + b ^ M * s = s * a ^ e := by
    have h1 : s * b ^ M + r = s * a ^ e := Nat.add_sub_of_le hnat_lo
    linarith
  refine ⟨e, he, ?_⟩
  rw [← heq]
  exact digits_isSuffix_add_mul_pow hb hs hr_lt

end Nat
