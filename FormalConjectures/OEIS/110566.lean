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
# $a(n) = \operatorname{lcm}\{1,2,\dots,n\}/\operatorname{denom}(H(n))$

*References:*
- [A110566](https://oeis.org/A110566)
-/

@[expose] public section

namespace OeisA110566

open Nat Finset Rat

/--
The primary defining sequence `a`.
$a(n) = \frac{\operatorname{lcm}_{k=1}^n k}{\operatorname{den}(H_n)}$
-/
def a (n : ℕ) : ℕ :=
  (Icc 1 n).lcm id / (harmonic n).den

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by simp [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 1 := by
  simp [a]
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by
  simp [a]
  norm_num
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by
  simp [a]
  norm_num
  decide

@[category test, AMS 11]
theorem a_5 : a 5 = 1 := by
  simp [a]
  norm_num
  decide

@[category test, AMS 11]
theorem a_6 : a 6 = 3 := by
  simp [a]
  norm_num
  decide


@[category API, AMS 11]
private lemma num_mul_eq_mul_den {r : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (h : r = (a : ℚ) / (b : ℚ)) : r.num * (b : ℤ) = a * (r.den : ℤ) := by
  have h1 : (r.num : ℚ) / (r.den : ℚ) = (a : ℚ) / (b : ℚ) := by
    rw [← h, Rat.num_div_den]
  have hd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
  have hb' : (b : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hb
  have h2 : (r.num : ℚ) * (b : ℚ) = (a : ℚ) * (r.den : ℚ) := by
    field_simp [hd, hb'] at h1
    linarith
  exact_mod_cast h2

@[category API, AMS 11]
private lemma den_dvd_of_eq_div {r : ℚ} {a : ℤ} {b : ℕ} (hb : b ≠ 0)
    (h : r = (a : ℚ) / (b : ℚ)) : r.den ∣ b := by
  have hmul := num_mul_eq_mul_den hb h
  have hnat : r.num.natAbs * b = a.natAbs * r.den := by
    have := congrArg Int.natAbs hmul
    simpa [Int.natAbs_mul] using this
  have hdvd : r.den ∣ r.num.natAbs * b := ⟨a.natAbs, by linarith⟩
  exact r.reduced.symm.dvd_of_dvd_mul_left hdvd

@[category API, AMS 11]
private lemma not_three_dvd_den_add {p q : ℚ} (hp : ¬ 3 ∣ p.den) (hq : ¬ 3 ∣ q.den) :
    ¬ 3 ∣ (p + q).den := by
  have hne : p.den * q.den ≠ 0 := mul_ne_zero p.den_nz q.den_nz
  have heq : p + q = ((p.num * q.den + q.num * p.den : ℤ) : ℚ) / ((p.den * q.den : ℕ) : ℚ) := by
    have hp' : p = (p.num : ℚ) / p.den := (Rat.num_div_den p).symm
    have hq' : q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    have hpd : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    conv_lhs => rw [hp', hq']
    push_cast
    field_simp [hpd, hqd]
  have hdvd := den_dvd_of_eq_div hne heq
  intro h3
  rcases Nat.prime_three.dvd_mul.mp (h3.trans hdvd) with h | h
  · exact hp h
  · exact hq h

@[category API, AMS 11]
private lemma not_three_dvd_den_inv_nat {k : ℕ} (hk : ¬ 3 ∣ k) :
    ¬ 3 ∣ ((k : ℚ)⁻¹).den := by
  by_cases h0 : k = 0
  · subst h0; norm_num
  · have hdvd : ((k : ℚ)⁻¹).den ∣ k :=
      den_dvd_of_eq_div (a := 1) h0 (by simp [one_div])
    exact fun h3 => hk (h3.trans hdvd)

@[category API, AMS 11]
private lemma step_div_three_add {q r : ℚ} {k : ℕ}
    (hqnum : ¬ (3 : ℤ) ∣ q.num) (hqden : 3 ^ k ∣ q.den) (hrden : ¬ 3 ∣ r.den) :
    ¬ (3 : ℤ) ∣ (q / 3 + r).num ∧ 3 ^ (k + 1) ∣ (q / 3 + r).den := by
  set s : ℚ := q / 3 + r
  set N : ℤ := q.num * r.den + 3 * q.den * r.num
  set D : ℕ := 3 * q.den * r.den
  have hD : D ≠ 0 := by positivity [q.den_nz, r.den_nz]
  have hs : s = (N : ℚ) / (D : ℚ) := by
    have hq' : q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    have hr' : r = (r.num : ℚ) / r.den := (Rat.num_div_den r).symm
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    have hrd : (r.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr r.den_nz
    simp only [s, N, D]
    conv_lhs => rw [hq', hr']
    push_cast
    field_simp [hqd, hrd]
  have hmul : s.num * (D : ℤ) = N * (s.den : ℤ) := num_mul_eq_mul_den hD hs
  have hN3 : ¬ 3 ∣ N.natAbs := by
    intro h3
    have h3z : (3 : ℤ) ∣ N := Int.ofNat_dvd_left.mpr h3
    have h3prod : (3 : ℤ) ∣ q.num * r.den := by
      have : q.num * r.den = N - 3 * q.den * r.num := by simp [N]
      rw [this]
      exact dvd_sub h3z ⟨(q.den : ℤ) * r.num, by ring⟩
    have h3nat : 3 ∣ q.num.natAbs * r.den := by
      have := Int.ofNat_dvd_left.mp h3prod
      simpa [Int.natAbs_mul] using this
    rcases Nat.prime_three.dvd_mul.mp h3nat with hq3 | hr3
    · exact hqnum (Int.ofNat_dvd_left.mpr hq3)
    · exact hrden hr3
  have hpowD : 3 ^ (k + 1) ∣ D := by
    rcases hqden with ⟨c, hc⟩
    refine ⟨c * r.den, ?_⟩
    simp only [D, hc, pow_succ]
    ring
  have hpowmul : 3 ^ (k + 1) ∣ N.natAbs * s.den := by
    have hnat : s.num.natAbs * D = N.natAbs * s.den := by
      have := congrArg Int.natAbs hmul
      simpa [Int.natAbs_mul] using this
    rw [← hnat]
    exact dvd_mul_of_dvd_right hpowD _
  have hcop : Nat.Coprime (3 ^ (k + 1)) N.natAbs :=
    (Nat.prime_three.coprime_iff_not_dvd.mpr hN3).pow_left _
  have hden : 3 ^ (k + 1) ∣ s.den := hcop.dvd_of_dvd_mul_left hpowmul
  have h3den : 3 ∣ s.den := (dvd_pow_self 3 (Nat.succ_ne_zero k)).trans hden
  have hnum : ¬ (3 : ℤ) ∣ s.num := by
    intro h3n
    have h3na : 3 ∣ s.num.natAbs := Int.ofNat_dvd_left.mp h3n
    have h3g : 3 ∣ Nat.gcd s.num.natAbs s.den := Nat.dvd_gcd h3na h3den
    rw [s.reduced] at h3g
    norm_num at h3g
  exact ⟨hnum, hden⟩

private def pairSum (m : ℕ) : ℚ :=
  ∑ j ∈ Finset.range m, (((3 * j + 1 : ℕ) : ℚ)⁻¹ + ((3 * j + 2 : ℕ) : ℚ)⁻¹)

@[category API, AMS 11]
private lemma harmonic_split_three (m : ℕ) :
    harmonic (3 * m) = harmonic m / 3 + pairSum m := by
  induction m with
  | zero => simp [pairSum]
  | succ m ih =>
    have h1 : 3 * (m + 1) = 3 * m + 3 := by omega
    have h3m : ((3 * m + 2 + 1 : ℕ) : ℚ)⁻¹ = ((m + 1 : ℕ) : ℚ)⁻¹ / 3 := by
      have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
      push_cast
      field_simp [hm1]
      ring
    rw [h1, harmonic_succ, harmonic_succ, harmonic_succ, ih, harmonic_succ, h3m]
    simp only [pairSum, Finset.sum_range_succ]
    push_cast
    ring

@[category API, AMS 11]
private lemma not_three_dvd_den_pairSum (m : ℕ) : ¬ 3 ∣ (pairSum m).den := by
  induction m with
  | zero => simp [pairSum]
  | succ m ih =>
    rw [pairSum, Finset.sum_range_succ, ← pairSum]
    refine not_three_dvd_den_add ih (not_three_dvd_den_add ?_ ?_)
    · exact not_three_dvd_den_inv_nat (by omega)
    · exact not_three_dvd_den_inv_nat (by omega)

@[category API, AMS 11]
private lemma harmonic_eq_div_three_add (n : ℕ) :
    ∃ r : ℚ, ¬ 3 ∣ r.den ∧ harmonic n = harmonic (n / 3) / 3 + r := by
  set m := n / 3
  have hmod : n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 := by omega
  rcases hmod with h0 | h1 | h2
  · have hn : n = 3 * m := by omega
    refine ⟨pairSum m, not_three_dvd_den_pairSum m, ?_⟩
    rw [hn, harmonic_split_three]
  · have hn : n = 3 * m + 1 := by omega
    refine ⟨pairSum m + ((3 * m + 1 : ℕ) : ℚ)⁻¹,
      not_three_dvd_den_add (not_three_dvd_den_pairSum m)
        (not_three_dvd_den_inv_nat (by omega)), ?_⟩
    rw [hn, harmonic_succ, harmonic_split_three]
    push_cast; ring
  · have hn : n = 3 * m + 2 := by omega
    refine ⟨pairSum m + ((3 * m + 1 : ℕ) : ℚ)⁻¹ + ((3 * m + 2 : ℕ) : ℚ)⁻¹,
      not_three_dvd_den_add
        (not_three_dvd_den_add (not_three_dvd_den_pairSum m) (not_three_dvd_den_inv_nat (by omega)))
        (not_three_dvd_den_inv_nat (by omega)), ?_⟩
    rw [hn, harmonic_succ, harmonic_succ, harmonic_split_three]
    push_cast; ring

private def IsMod3 (q : ℚ) (c : ZMod 3) : Prop :=
  ¬ 3 ∣ q.den ∧ (q.num : ZMod 3) = c * (q.den : ZMod 3)

@[category API, AMS 11]
private lemma not_three_dvd_num_of_isMod3 {q : ℚ} {c : ZMod 3}
    (hc : c ≠ 0) (hq : IsMod3 q c) : ¬ (3 : ℤ) ∣ q.num := by
  intro h3
  have h0 : (q.num : ZMod 3) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd q.num 3).mpr h3
  have hd : (q.den : ZMod 3) ≠ 0 := by
    intro hd0
    exact hq.1 ((ZMod.natCast_eq_zero_iff q.den 3).mp hd0)
  have := hq.2
  rw [h0] at this
  exact mul_ne_zero hc hd this.symm

@[category API, AMS 11]
private lemma isMod3_of_eq_div {q : ℚ} {a : ℤ} {b : ℕ} {c : ZMod 3}
    (hb3 : ¬ 3 ∣ b) (hq : q = (a : ℚ) / (b : ℚ))
    (hmod : (a : ZMod 3) = c * (b : ZMod 3)) : IsMod3 q c := by
  have hb0 : b ≠ 0 := fun h => hb3 (h ▸ dvd_zero 3)
  have hdvd := den_dvd_of_eq_div hb0 hq
  have hqd3 : ¬ 3 ∣ q.den := fun h => hb3 (h.trans hdvd)
  refine ⟨hqd3, ?_⟩
  have hmul := congrArg (Int.cast (R := ZMod 3)) (num_mul_eq_mul_den hb0 hq)
  push_cast at hmul
  rw [hmod] at hmul
  have hbZ : (b : ZMod 3) ≠ 0 := fun h => hb3 ((ZMod.natCast_eq_zero_iff b 3).mp h)
  have : ((q.num : ZMod 3) - c * (q.den : ZMod 3)) * (b : ZMod 3) = 0 := by
    linear_combination hmul
  exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hbZ)

@[category API, AMS 11]
private lemma isMod3_add {p q : ℚ} {a b : ZMod 3}
    (hp : IsMod3 p a) (hq : IsMod3 q b) : IsMod3 (p + q) (a + b) := by
  have h3mul : ¬ 3 ∣ p.den * q.den := fun h =>
    (Nat.prime_three.dvd_mul.mp h).elim hp.1 hq.1
  refine isMod3_of_eq_div (a := p.num * q.den + q.num * p.den) h3mul ?_ ?_
  · have hp' : p = (p.num : ℚ) / p.den := (Rat.num_div_den p).symm
    have hq' : q = (q.num : ℚ) / q.den := (Rat.num_div_den q).symm
    have hpd : (p.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr p.den_nz
    have hqd : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
    conv_lhs => rw [hp', hq']
    push_cast
    field_simp [hpd, hqd]
  · push_cast
    rw [hp.2, hq.2]
    ring

@[category API, AMS 11]
private lemma isMod3_pair_term (j : ℕ) :
    IsMod3 (((3 * j + 1 : ℕ) : ℚ)⁻¹ + ((3 * j + 2 : ℕ) : ℚ)⁻¹) 0 := by
  have h1 : (3 * j + 1 : ℕ) ≠ 0 := by omega
  have h2 : (3 * j + 2 : ℕ) ≠ 0 := by omega
  refine isMod3_of_eq_div (a := (3 * (2 * j + 1) : ℕ)) (b := (3 * j + 1) * (3 * j + 2))
    ?_ ?_ ?_
  · intro h
    rcases Nat.prime_three.dvd_mul.mp h with h | h <;> omega
  · have h1' : ((3 * j + 1 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h1
    have h2' : ((3 * j + 2 : ℕ) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr h2
    push_cast
    field_simp [h1', h2']
    ring
  · push_cast
    have h30 : (3 : ZMod 3) = 0 := by decide
    simp [h30]

@[category API, AMS 11]
private lemma isMod3_pairSum (m : ℕ) : IsMod3 (pairSum m) 0 := by
  induction m with
  | zero =>
    refine ⟨by decide, by simp [pairSum]⟩
  | succ m ih =>
    rw [pairSum, Finset.sum_range_succ, ← pairSum]
    simpa using isMod3_add ih (isMod3_pair_term m)

@[category API, AMS 11]
private lemma not_three_dvd_num_base :
    ∀ n ∈ ({1, 6, 8, 21, 23, 66, 67, 68} : Finset ℕ), ¬ (3 : ℤ) ∣ (harmonic n).num := by
  have h1 : harmonic 1 = 1 := by norm_num [harmonic]
  have h2 : harmonic 2 = 3 / 2 := by norm_num [harmonic]
  have h7 : harmonic 7 = 363 / 140 := by norm_num [harmonic]
  have h22 : harmonic 22 = 19093197 / 5173168 := by norm_num [harmonic]
  have hm6 : IsMod3 (harmonic 6) 2 := by
    have h6 : harmonic 6 = harmonic 2 / 3 + pairSum 2 := harmonic_split_three 2
    rw [h6, h2]
    have hdiv : IsMod3 ((3 / 2 : ℚ) / 3) 2 :=
      isMod3_of_eq_div (a := 1) (b := 2) (by decide) (by norm_num) (by decide)
    simpa using isMod3_add hdiv (isMod3_pairSum 2)
  have hm8 : IsMod3 (harmonic 8) 2 := by
    have h8 : harmonic 8 = harmonic 6 + (((3 * 2 + 1 : ℕ) : ℚ)⁻¹ + ((3 * 2 + 2 : ℕ) : ℚ)⁻¹) := by
      rw [harmonic_succ, harmonic_succ]; push_cast; ring
    rw [h8]
    simpa using isMod3_add hm6 (isMod3_pair_term 2)
  have hm21 : IsMod3 (harmonic 21) 2 := by
    have h21 : harmonic 21 = harmonic 7 / 3 + pairSum 7 := harmonic_split_three 7
    rw [h21, h7]
    have hdiv : IsMod3 ((363 / 140 : ℚ) / 3) 2 :=
      isMod3_of_eq_div (a := 121) (b := 140) (by decide) (by norm_num) (by decide)
    simpa using isMod3_add hdiv (isMod3_pairSum 7)
  have hm23 : IsMod3 (harmonic 23) 2 := by
    have h23 : harmonic 23 = harmonic 21 + (((3 * 7 + 1 : ℕ) : ℚ)⁻¹ + ((3 * 7 + 2 : ℕ) : ℚ)⁻¹) := by
      rw [harmonic_succ, harmonic_succ]; push_cast; ring
    rw [h23]
    simpa using isMod3_add hm21 (isMod3_pair_term 7)
  have hm66 : IsMod3 (harmonic 66) 1 := by
    have h66 : harmonic 66 = harmonic 22 / 3 + pairSum 22 := harmonic_split_three 22
    rw [h66, h22]
    have hdiv : IsMod3 ((19093197 / 5173168 : ℚ) / 3) 1 :=
      isMod3_of_eq_div (a := 6364399) (b := 5173168) (by decide) (by norm_num) (by decide)
    simpa using isMod3_add hdiv (isMod3_pairSum 22)
  have hm67 : IsMod3 (harmonic 67) 2 := by
    have h67 : harmonic 67 = harmonic 66 + ((67 : ℕ) : ℚ)⁻¹ := by
      rw [harmonic_succ]
    rw [h67]
    have hinv : IsMod3 (((67 : ℕ) : ℚ)⁻¹) 1 :=
      isMod3_of_eq_div (a := 1) (b := 67) (by decide) (by norm_num) (by decide)
    have h11 : (1 + 1 : ZMod 3) = 2 := by decide
    rw [← h11]
    exact isMod3_add hm66 hinv
  have hm68 : IsMod3 (harmonic 68) 1 := by
    have h68 :
        harmonic 68 = harmonic 66 + (((3 * 22 + 1 : ℕ) : ℚ)⁻¹ + ((3 * 22 + 2 : ℕ) : ℚ)⁻¹) := by
      rw [harmonic_succ, harmonic_succ]; push_cast; ring
    rw [h68]
    simpa using isMod3_add hm66 (isMod3_pair_term 22)
  intro n hn
  simp only [Finset.mem_insert, Finset.mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · rw [h1]; decide
  · exact not_three_dvd_num_of_isMod3 (by decide) hm6
  · exact not_three_dvd_num_of_isMod3 (by decide) hm8
  · exact not_three_dvd_num_of_isMod3 (by decide) hm21
  · exact not_three_dvd_num_of_isMod3 (by decide) hm23
  · exact not_three_dvd_num_of_isMod3 (by decide) hm66
  · exact not_three_dvd_num_of_isMod3 (by decide) hm67
  · exact not_three_dvd_num_of_isMod3 (by decide) hm68

@[category API, AMS 11]
private lemma harmonic_three_adic_bound :
    ∀ n : ℕ, 0 < n →
      3 ^ (Nat.log 3 n - 3) ∣ (harmonic n).den ∧
        (n ∉ ({2, 7, 22} : Finset ℕ) → ¬ (3 : ℤ) ∣ (harmonic n).num) := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro hn
    by_cases hlt : n < 3
    · have hlog : Nat.log 3 n = 0 := Nat.log_eq_zero_iff.mpr (Or.inl hlt)
      refine ⟨by simp [hlog], fun hnot => ?_⟩
      have hn1 : n = 1 := by
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        omega
      subst hn1
      exact not_three_dvd_num_base 1 (by decide)
    · have hm0 : 0 < n / 3 := by omega
      have hmlt : n / 3 < n := Nat.div_lt_self hn (by omega)
      have hlog : Nat.log 3 n = Nat.log 3 (n / 3) + 1 :=
        Nat.log_of_one_lt_of_le (by omega) (by omega)
      by_cases hmJ : n / 3 ∈ ({2, 7, 22} : Finset ℕ)
      · have hnlt : n < 81 := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hmJ
          omega
        have hlogle : Nat.log 3 n ≤ 3 := by
          have : Nat.log 3 n < 4 := (Nat.log_lt_iff_lt_pow (by omega) (by omega)).mpr (by omega)
          omega
        refine ⟨by simp [Nat.sub_eq_zero_of_le hlogle], fun hnot => ?_⟩
        have hbase : n ∈ ({1, 6, 8, 21, 23, 66, 67, 68} : Finset ℕ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hmJ hnot ⊢
          omega
        exact not_three_dvd_num_base n hbase
      · obtain ⟨hden_m, hnum_m⟩ := ih (n / 3) hmlt hm0
        have hqnum := hnum_m hmJ
        obtain ⟨r, hrden, heq⟩ := harmonic_eq_div_three_add n
        obtain ⟨hnum_n, hden_n⟩ := step_div_three_add hqnum hden_m hrden
        rw [← heq] at hnum_n hden_n
        refine ⟨?_, fun _ => hnum_n⟩
        have hsub : Nat.log 3 n - 3 ≤ Nat.log 3 (n / 3) - 3 + 1 := by omega
        exact (pow_dvd_pow 3 hsub).trans hden_n

@[category API, AMS 11]
private lemma den_harmonic_dvd_lcm (n : ℕ) : (harmonic n).den ∣ (Icc 1 n).lcm id := by
  set L := (Icc 1 n).lcm id
  have hL0 : L ≠ 0 := by
    intro h0
    have hmem : ∃ x ∈ Icc 1 n, id x = 0 := by
      rw [Finset.lcm_eq_zero_iff] at h0
      exact h0
    rcases hmem with ⟨x, hx, hx0⟩
    simp only [Finset.mem_Icc, id_eq] at hx hx0
    omega
  have hsum : (L : ℚ) * harmonic n = ((∑ k ∈ Icc 1 n, L / k : ℕ) : ℚ) := by
    rw [harmonic_eq_sum_Icc, Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk0 : k ≠ 0 := by simp only [Finset.mem_Icc] at hk; omega
    have hkdvd : k ∣ L := Finset.dvd_lcm hk
    have hkQ : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hk0
    rw [← div_eq_mul_inv, Nat.cast_div hkdvd hkQ]
  have heq : harmonic n = (((∑ k ∈ Icc 1 n, L / k : ℕ) : ℤ) : ℚ) / (L : ℚ) := by
    have hLQ : (L : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hL0
    rw [Int.cast_natCast, ← hsum]
    field_simp [hLQ]
  exact den_dvd_of_eq_div hL0 heq

@[category API, AMS 11]
private lemma prime_pow_dvd_lcm_iff {p k : ℕ} (hp : p.Prime) (hk : 0 < k) (s : Finset ℕ) :
    p ^ k ∣ s.lcm id → ∃ x ∈ s, p ^ k ∣ x := by
  induction s using Finset.induction_on with
  | empty =>
    intro h
    simp only [Finset.lcm_empty] at h
    have := Nat.le_of_dvd (by decide) h
    have : 1 < p ^ k := one_lt_pow₀ hp.one_lt (by omega)
    omega
  | @insert b s hbs ih =>
    intro h
    rw [Finset.lcm_insert] at h
    simp only [id_eq] at h
    have hmul : p ^ k ∣ b ∨ p ^ k ∣ s.lcm id := by
      by_cases hb0 : b = 0
      · left; simp [hb0]
      by_cases hs0 : s.lcm id = 0
      · right; simp [hs0]
      have hfac := (hp.pow_dvd_iff_le_factorization (Nat.lcm_ne_zero hb0 hs0)).mp h
      rw [Nat.factorization_lcm hb0 hs0, Finsupp.sup_apply] at hfac
      rcases le_max_iff.mp hfac with h1 | h2
      · left; exact (hp.pow_dvd_iff_le_factorization hb0).mpr h1
      · right; exact (hp.pow_dvd_iff_le_factorization hs0).mpr h2
    rcases hmul with hb | hs
    · exact ⟨b, Finset.mem_insert_self b s, hb⟩
    · rcases ih hs with ⟨x, hx, hxd⟩
      exact ⟨x, Finset.mem_insert_of_mem hx, hxd⟩

@[category API, AMS 11]
private lemma not_pow_succ_log_dvd_lcm (n : ℕ) :
    ¬ 3 ^ (Nat.log 3 n + 1) ∣ (Icc 1 n).lcm id := by
  intro h
  rcases prime_pow_dvd_lcm_iff Nat.prime_three (Nat.succ_pos _) (Icc 1 n) h with ⟨x, hx, hxd⟩
  simp only [Finset.mem_Icc] at hx
  have hle : 3 ^ (Nat.log 3 n + 1) ≤ x := Nat.le_of_dvd (by omega) hxd
  have hlt : n < 3 ^ (Nat.log 3 n + 1) := Nat.lt_pow_succ_log_self (by omega) n
  omega

/--
It was conjectured that every odd number occurs in this sequence.
This is false: $81$ (indeed, any multiple of $81 = 3^4$) never occurs in $a(n)$, because
the 3-adic valuation of $\operatorname{den}(H_n)$ satisfies $v_3(\operatorname{lcm}(1,\dots,n))
\le v_3(\operatorname{den}(H_n)) + 3$ for all $n \ge 1$ (since $3 \mid \operatorname{num}(H_n)$
only for $n \in \{2, 7, 22\}$).
-/
@[category research solved, AMS 11]
theorem conjecture :
    ¬ ∀ m : ℕ, Odd m → ∃ n > 0, a n = m := by
  intro h
  obtain ⟨n, hn, han⟩ := h 81 ⟨40, rfl⟩
  have hdvd : (harmonic n).den ∣ (Icc 1 n).lcm id := den_harmonic_dvd_lcm n
  have hmul : 81 * (harmonic n).den = (Icc 1 n).lcm id := by
    rw [← han, a, Nat.div_mul_cancel hdvd]
  have hden := (harmonic_three_adic_bound n hn).1
  have h3pow : 3 ^ (Nat.log 3 n + 1) ∣ (Icc 1 n).lcm id := by
    rw [← hmul]
    by_cases hle : Nat.log 3 n ≤ 3
    · have hpow : 3 ^ (Nat.log 3 n + 1) ∣ 81 :=
        (pow_dvd_pow 3 (by omega : Nat.log 3 n + 1 ≤ 4)).trans (by norm_num : 3 ^ 4 ∣ 81)
      exact hpow.trans (dvd_mul_right 81 _)
    · have h4 : (81 : ℕ) = 3 ^ 4 := by norm_num
      rw [h4]
      have hexp : Nat.log 3 n + 1 = 4 + (Nat.log 3 n - 3) := by omega
      rw [hexp, pow_add]
      exact mul_dvd_mul_left (3 ^ 4) hden
  exact not_pow_succ_log_dvd_lcm n h3pow

end OeisA110566
