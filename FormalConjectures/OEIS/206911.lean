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
# Position of $n$-th partial sum of the harmonic series when jointly ranked with $\{\log(k+1)\}$

Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly ranked
with the set $\{\log(k+1)\}$; complement of A206912.

*References:*
- [A206911](https://oeis.org/A206911)
- T. Adamczewski, "OEIS Open: How many conjectures can language models turn into theorems?",
  [arXiv:2608.11941](https://arxiv.org/abs/2608.11941) [cs.AI], 2026.
-/

@[expose] public section

namespace OeisA206911

/-- Position of $n$-th partial sum of the harmonic series when all the partial sums are jointly
ranked with the set $\{\log(k+1)\}$. -/
noncomputable def a (n : ℕ) : ℕ :=
  n + (Int.floor (Real.exp (harmonic n : ℝ) - 1)).toNat

@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  have h : ⌊Real.exp 1 - 1⌋ = 1 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [Real.exp_one_gt_d9, Real.exp_one_lt_d9] }
  have hsum : (harmonic 1 : ℝ) = 1 := by norm_num [harmonic]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by
  have hexp : (4 : ℝ) < Real.exp (3 / 2) ∧ Real.exp (3 / 2) < 5 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (3 / 2) := Real.exp_pos _
    have hsq : (Real.exp (3 / 2)) ^ 2 = (Real.exp 1) ^ 3 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · nlinarith [sq_nonneg (Real.exp 1 - 2.7182818283)]
    · nlinarith [sq_nonneg (2.7182818286 - Real.exp 1)]
  have h : ⌊Real.exp (3 / 2) - 1⌋ = 3 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 2 : ℝ) = 3 / 2 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 8 := by
  have hexp : (6 : ℝ) < Real.exp (11 / 6) ∧ Real.exp (11 / 6) < 7 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (11 / 6) := Real.exp_pos _
    have hpow : (Real.exp (11 / 6)) ^ 6 = (Real.exp 1) ^ 11 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (6 : ℝ) ^ 6 < (Real.exp (11 / 6)) ^ 6 := by
        rw [hpow]
        calc (6 : ℝ) ^ 6 < 2.7182818283 ^ 11 := by norm_num
          _ < (Real.exp 1) ^ 11 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 6 hpos.le this
    · have : (Real.exp (11 / 6)) ^ 6 < (7 : ℝ) ^ 6 := by
        rw [hpow]
        calc (Real.exp 1) ^ 11 < 2.7182818286 ^ 11 := by gcongr
          _ < (7 : ℝ) ^ 6 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 6 (by norm_num) this
  have h : ⌊Real.exp (11 / 6) - 1⌋ = 5 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 3 : ℝ) = 11 / 6 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 11 := by
  have hexp : (8 : ℝ) < Real.exp (25 / 12) ∧ Real.exp (25 / 12) < 9 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (25 / 12) := Real.exp_pos _
    have hpow : (Real.exp (25 / 12)) ^ 12 = (Real.exp 1) ^ 25 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (8 : ℝ) ^ 12 < (Real.exp (25 / 12)) ^ 12 := by
        rw [hpow]
        calc (8 : ℝ) ^ 12 < 2.7182818283 ^ 25 := by norm_num
          _ < (Real.exp 1) ^ 25 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 12 hpos.le this
    · have : (Real.exp (25 / 12)) ^ 12 < (9 : ℝ) ^ 12 := by
        rw [hpow]
        calc (Real.exp 1) ^ 25 < 2.7182818286 ^ 25 := by gcongr
          _ < (9 : ℝ) ^ 12 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 12 (by norm_num) this
  have h : ⌊Real.exp (25 / 12) - 1⌋ = 7 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 4 : ℝ) = 25 / 12 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 13 := by
  have hexp : (9 : ℝ) < Real.exp (137 / 60) ∧ Real.exp (137 / 60) < 10 := by
    have hgt := Real.exp_one_gt_d9
    have hlt := Real.exp_one_lt_d9
    have hpos : 0 < Real.exp (137 / 60) := Real.exp_pos _
    have hpow : (Real.exp (137 / 60)) ^ 60 = (Real.exp 1) ^ 137 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      ring_nf
    constructor
    · have : (9 : ℝ) ^ 60 < (Real.exp (137 / 60)) ^ 60 := by
        rw [hpow]
        calc (9 : ℝ) ^ 60 < 2.7182818283 ^ 137 := by norm_num
          _ < (Real.exp 1) ^ 137 := by gcongr
      exact lt_of_pow_lt_pow_left₀ 60 hpos.le this
    · have : (Real.exp (137 / 60)) ^ 60 < (10 : ℝ) ^ 60 := by
        rw [hpow]
        calc (Real.exp 1) ^ 137 < 2.7182818286 ^ 137 := by gcongr
          _ < (10 : ℝ) ^ 60 := by norm_num
      exact lt_of_pow_lt_pow_left₀ 60 (by norm_num) this
  have h : ⌊Real.exp (137 / 60) - 1⌋ = 8 := by
    rw [Int.floor_eq_iff]
    constructor <;> { norm_num; linarith [hexp.1, hexp.2] }
  have hsum : (harmonic 5 : ℝ) = 137 / 60 := by
    norm_num [harmonic, Finset.sum_range_succ]
  unfold a
  rw [hsum, h]
  rfl

/-- The difference sequence $d(n) = a(n+1) - a(n)$. -/
noncomputable def diff (n : ℕ) : ℤ :=
  (a (n + 1) : ℤ) - (a n : ℤ)

/-- The number of $3$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count3 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 3 then 1 else 0

/-- The number of $2$s in the first $N$ terms of the difference sequence $d(1), \dots, d(N)$. -/
noncomputable def count2 (N : ℕ) : ℕ :=
  ∑ n ∈ Finset.range N, if diff (n + 1) = 2 then 1 else 0

private lemma harmonic_succ_real (n : ℕ) :
    (harmonic (n + 1) : ℝ) = (harmonic n : ℝ) + 1 / ((n : ℝ) + 1) := by
  rw [harmonic_succ]
  push_cast
  rw [one_div]

private lemma log_add_one_le_harmonic (n : ℕ) :
    Real.log ((n : ℝ) + 1) ≤ (harmonic n : ℝ) := by
  induction n with
  | zero => simp [harmonic]
  | succ n ih =>
    rw [harmonic_succ_real]
    have h1 : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have h2 : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hlog : Real.log (((n : ℝ) + 2) / ((n : ℝ) + 1)) ≤
        ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos h2 h1)
    rw [Real.log_div h2.ne' h1.ne'] at hlog
    have hfrac : ((n : ℝ) + 2) / ((n : ℝ) + 1) - 1 = 1 / ((n : ℝ) + 1) := by
      field_simp
      ring
    push_cast
    rw [show (n : ℝ) + 1 + 1 = (n : ℝ) + 2 by ring]
    linarith

private lemma add_one_le_exp_harmonic (n : ℕ) :
    (n : ℝ) + 1 ≤ Real.exp (harmonic n : ℝ) := by
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  calc (n : ℝ) + 1 = Real.exp (Real.log ((n : ℝ) + 1)) := (Real.exp_log hpos).symm
    _ ≤ Real.exp (harmonic n : ℝ) := Real.exp_le_exp.mpr (log_add_one_le_harmonic n)

private lemma one_lt_exp_harmonic_sub (n : ℕ) (hn : 1 ≤ n) :
    1 < Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) := by
  rw [harmonic_succ_real, Real.exp_add]
  have hpos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hinv_pos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
  have hexp_gt : 1 / ((n : ℝ) + 1) < Real.exp (1 / ((n : ℝ) + 1)) - 1 := by
    linarith [Real.add_one_lt_exp hinv_pos.ne']
  have hbase : (n : ℝ) + 1 ≤ Real.exp (harmonic n : ℝ) := add_one_le_exp_harmonic n
  have hprod : 1 < Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by
    calc (1 : ℝ) = ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) := by field_simp
      _ < Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by
        calc ((n : ℝ) + 1) * (1 / ((n : ℝ) + 1)) < ((n : ℝ) + 1) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by gcongr
          _ ≤ Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by gcongr; linarith
  linarith

private lemma two_mul_lt_log_div {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    2 * t < Real.log ((1 + t) / (1 - t)) := by
  let f : ℝ → ℝ := fun x => Real.log (1 + x) - Real.log (1 - x) - 2 * x
  have hderiv : ∀ x ∈ Set.Ico (0 : ℝ) 1,
      HasDerivAt f (1 / (1 + x) - (-1) / (1 - x) - 2) x := by
    intro x hx
    have h1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h2 : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact (hd1.sub hd2).sub hd3
  have hcont : ContinuousOn f (Set.Ico 0 1) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : StrictMonoOn f (Set.Ico 0 1) := by
    apply strictMonoOn_of_deriv_pos (convex_Ico 0 1) hcont
    intro x hx
    rw [interior_Ico] at hx
    rw [(hderiv x ⟨hx.1.le, hx.2⟩).deriv]
    have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
    have h2 : (0 : ℝ) < 1 - x := by linarith [hx.2]
    have heq : 1 / (1 + x) - (-1) / (1 - x) - 2 = 2 * x ^ 2 / ((1 + x) * (1 - x)) := by
      field_simp
      ring
    rw [heq]
    have hx0 : 0 < x := hx.1
    exact div_pos (by positivity) (mul_pos h1 h2)
  have hlt : f 0 < f t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0.le, ht1⟩ ht0
  have hf0 : f 0 = 0 := by simp [f]
  have hft : f t = Real.log ((1 + t) / (1 - t)) - 2 * t := by
    simp only [f]
    rw [Real.log_div (by linarith) (by linarith)]
  linarith

private lemma log_div_sub_two_mul_le {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1 / 2) :
    Real.log ((1 + t) / (1 - t)) - 2 * t ≤ 8 / 9 * t ^ 3 := by
  let g : ℝ → ℝ := fun x => 8 / 9 * x ^ 3 - (Real.log (1 + x) - Real.log (1 - x) - 2 * x)
  have hderiv : ∀ x ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (8 / 3 * x ^ 2 - (1 / (1 + x) - (-1) / (1 - x) - 2)) x := by
    intro x hx
    have h1 : (1 + x : ℝ) ≠ 0 := by linarith [hx.1]
    have h2 : (1 - x : ℝ) ≠ 0 := by linarith [hx.2]
    have hd0 : HasDerivAt (fun y : ℝ => 8 / 9 * y ^ 3) (8 / 3 * x ^ 2) x := by
      have h := (hasDerivAt_pow 3 x).const_mul (8 / 9 : ℝ)
      have heq : (8 / 9 : ℝ) * (↑(3 : ℕ) * x ^ (3 - 1)) = 8 / 3 * x ^ 2 := by norm_num; ring
      rwa [heq] at h
    have hd1 : HasDerivAt (fun y : ℝ => Real.log (1 + y)) (1 / (1 + x)) x := by
      simpa using ((hasDerivAt_id x).const_add 1).log h1
    have hd2 : HasDerivAt (fun y : ℝ => Real.log (1 - y)) ((-1) / (1 - x)) x := by
      simpa using ((hasDerivAt_id x).const_sub 1).log h2
    have hd3 : HasDerivAt (fun y : ℝ => 2 * y) 2 x := by
      simpa using (hasDerivAt_id x).const_mul (2 : ℝ)
    exact hd0.sub ((hd1.sub hd2).sub hd3)
  have hcont : ContinuousOn g (Set.Icc 0 (1 / 2)) := fun x hx =>
    (hderiv x hx).continuousAt.continuousWithinAt
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2)) hcont
    · intro x hx
      rw [interior_Icc] at hx
      exact (hderiv x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
    · intro x hx
      rw [interior_Icc] at hx
      rw [(hderiv x ⟨hx.1.le, hx.2.le⟩).deriv]
      have h1 : (0 : ℝ) < 1 + x := by linarith [hx.1]
      have h2 : (0 : ℝ) < 1 - x := by linarith [hx.2]
      have heq : 8 / 3 * x ^ 2 - (1 / (1 + x) - (-1) / (1 - x) - 2) =
          2 * x ^ 2 * (1 - 4 * x ^ 2) / (3 * (1 + x) * (1 - x)) := by
        field_simp
        ring
      rw [heq]
      have hnum : 0 ≤ 1 - 4 * x ^ 2 := by nlinarith [hx.1, hx.2]
      exact div_nonneg (by positivity) (by positivity)
  have hle : g 0 ≤ g t := hmono ⟨le_rfl, by norm_num⟩ ⟨ht0, ht1⟩ ht0
  have hg0 : g 0 = 0 := by simp [g]
  have hgt : g t = 8 / 9 * t ^ 3 - (Real.log ((1 + t) / (1 - t)) - 2 * t) := by
    simp only [g]
    rw [Real.log_div (by linarith) (by linarith)]
  linarith

private noncomputable def u (n : ℕ) : ℝ :=
  (harmonic n : ℝ) - Real.log ((n : ℝ) + 1 / 2)

private lemma u_sub_u_succ_pos (n : ℕ) (hn : 1 ≤ n) : 0 < u n - u (n + 1) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let t : ℝ := 1 / (2 * (n : ℝ) + 2)
  have ht0 : 0 < t := by positivity
  have ht1 : t < 1 := by
    dsimp [t]
    rw [div_lt_one (by linarith)]
    linarith
  have hratio : (1 + t) / (1 - t) = ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    dsimp [t]
    field_simp
    ring
  have hlt := two_mul_lt_log_div ht0 ht1
  rw [hratio, Real.log_div (by linarith) (by linarith)] at hlt
  have h2t : 2 * t = 1 / ((n : ℝ) + 1) := by
    dsimp [t]
    rw [mul_one_div, div_eq_div_iff (by linarith) (by linarith)]
    ring
  rw [h2t] at hlt
  simp only [u, harmonic_succ_real]
  push_cast
  have hcast : ((n : ℝ) + 1 + 1 / 2) = (n : ℝ) + 3 / 2 := by ring
  rw [hcast]
  linarith

private lemma u_antitone : Antitone (fun k : ℕ => u (k + 1)) :=
  antitone_nat_of_succ_le fun k => by linarith [u_sub_u_succ_pos (k + 1) (by omega)]

private lemma u_sub_u_succ_le (n : ℕ) (hn : 1 ≤ n) :
    u n - u (n + 1) ≤ 1 / (18 * (n : ℝ) ^ 2) - 1 / (18 * ((n : ℝ) + 1) ^ 2) := by
  have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  let t : ℝ := 1 / (2 * (n : ℝ) + 2)
  have ht0 : 0 ≤ t := by positivity
  have ht1 : t ≤ 1 / 2 := by
    dsimp [t]
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    linarith
  have hratio : (1 + t) / (1 - t) = ((n : ℝ) + 3 / 2) / ((n : ℝ) + 1 / 2) := by
    rw [div_eq_div_iff (by linarith) (by linarith)]
    dsimp [t]
    field_simp
    ring
  have hle := log_div_sub_two_mul_le ht0 ht1
  rw [hratio, Real.log_div (by linarith) (by linarith)] at hle
  have h2t : 2 * t = 1 / ((n : ℝ) + 1) := by
    dsimp [t]
    rw [mul_one_div, div_eq_div_iff (by linarith) (by linarith)]
    ring
  have h89 : 8 / 9 * t ^ 3 = 1 / (9 * ((n : ℝ) + 1) ^ 3) := by
    dsimp [t]
    field_simp
    ring
  rw [h2t, h89] at hle
  have hstep : 1 / (9 * ((n : ℝ) + 1) ^ 3) ≤
      1 / (18 * (n : ℝ) ^ 2) - 1 / (18 * ((n : ℝ) + 1) ^ 2) := by
    have hdiff : 1 / (18 * (n : ℝ) ^ 2) - 1 / (18 * ((n : ℝ) + 1) ^ 2) -
        1 / (9 * ((n : ℝ) + 1) ^ 3) =
        (3 * (n : ℝ) + 1) / (18 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3) := by
      field_simp
      ring
    have hnonneg : 0 ≤ (3 * (n : ℝ) + 1) / (18 * (n : ℝ) ^ 2 * ((n : ℝ) + 1) ^ 3) := by
      positivity
    linarith
  have hu : u n - u (n + 1) =
      Real.log ((n : ℝ) + 3 / 2) - Real.log ((n : ℝ) + 1 / 2) - 1 / ((n : ℝ) + 1) := by
    simp only [u, harmonic_succ_real]
    push_cast
    have hcast : ((n : ℝ) + 1 + 1 / 2) = (n : ℝ) + 3 / 2 := by ring
    rw [hcast]
    ring
  linarith

private lemma exp_harmonic_sub_lt_two (n : ℕ) (hn : 5 ≤ n) :
    Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) < 2 := by
  have hn' : (5 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hu_le : u n ≤ u 1 := by
    have := u_antitone (show 0 ≤ n - 1 by omega)
    simpa [Nat.sub_add_cancel (show 1 ≤ n by omega)] using this
  have hu1 : u 1 = 1 - Real.log (3 / 2) := by
    simp only [u, harmonic]
    norm_num
  have hexp_u1 : Real.exp (u 1) = 2 * Real.exp 1 / 3 := by
    rw [hu1, Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 3 / 2)]
    ring
  have hexp_Hn : Real.exp (harmonic n : ℝ) ≤ ((n : ℝ) + 1 / 2) * (2 * Real.exp 1 / 3) := by
    have h1 : (harmonic n : ℝ) = Real.log ((n : ℝ) + 1 / 2) + u n := by
      simp only [u]; ring
    rw [h1, Real.exp_add, Real.exp_log (by linarith)]
    calc ((n : ℝ) + 1 / 2) * Real.exp (u n)
        ≤ ((n : ℝ) + 1 / 2) * Real.exp (u 1) := by gcongr
      _ = ((n : ℝ) + 1 / 2) * (2 * Real.exp 1 / 3) := by rw [hexp_u1]
  have hexp_inv : Real.exp (1 / ((n : ℝ) + 1)) - 1 ≤ 1 / (n : ℝ) := by
    have hneg := Real.add_one_le_exp (-(1 / ((n : ℝ) + 1)))
    rw [Real.exp_neg] at hneg
    have hlhs : -(1 / ((n : ℝ) + 1)) + 1 = (n : ℝ) / ((n : ℝ) + 1) := by
      field_simp; ring
    rw [hlhs] at hneg
    have hpos_lhs : (0 : ℝ) < (n : ℝ) / ((n : ℝ) + 1) := by positivity
    have hinv_le : Real.exp (1 / ((n : ℝ) + 1)) ≤ ((n : ℝ) + 1) / (n : ℝ) := by
      have := inv_anti₀ hpos_lhs hneg
      simpa [inv_div] using this
    have hrhs : ((n : ℝ) + 1) / (n : ℝ) - 1 = 1 / (n : ℝ) := by
      field_simp; ring
    linarith
  have hdiff_eq : Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) =
      Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) := by
    rw [harmonic_succ_real, Real.exp_add]
    ring
  rw [hdiff_eq]
  have hnonneg : 0 ≤ Real.exp (1 / ((n : ℝ) + 1)) - 1 := by
    have hinv0 : (0 : ℝ) ≤ 1 / ((n : ℝ) + 1) := by positivity
    linarith [Real.add_one_le_exp (1 / ((n : ℝ) + 1))]
  have hprod : Real.exp (harmonic n : ℝ) * (Real.exp (1 / ((n : ℝ) + 1)) - 1) ≤
      ((n : ℝ) + 1 / 2) * (2 * Real.exp 1 / 3) * (1 / (n : ℝ)) :=
    mul_le_mul hexp_Hn hexp_inv hnonneg (by positivity)
  have hbound : ((n : ℝ) + 1 / 2) * (2 * Real.exp 1 / 3) * (1 / (n : ℝ)) ≤
      (2 * Real.exp 1 / 3) * (11 / 10) := by
    have heq : ((n : ℝ) + 1 / 2) * (2 * Real.exp 1 / 3) * (1 / (n : ℝ)) =
        (2 * Real.exp 1 / 3) * (1 + 1 / (2 * (n : ℝ))) := by
      field_simp
    rw [heq]
    have hfrac : 1 + 1 / (2 * (n : ℝ)) ≤ 11 / 10 := by
      have : 1 / (2 * (n : ℝ)) ≤ 1 / 10 := by
        rw [div_le_div_iff₀ (by linarith) (by norm_num)]
        linarith
      linarith
    have hepos : (0 : ℝ) ≤ 2 * Real.exp 1 / 3 := by positivity
    exact mul_le_mul_of_nonneg_left hfrac hepos
  have he_lt := Real.exp_one_lt_d9
  linarith

private lemma a_cast_eq (n : ℕ) (hn : 1 ≤ n) :
    (a n : ℤ) = (n : ℤ) + ⌊Real.exp (harmonic n : ℝ) - 1⌋ := by
  have hge : (2 : ℝ) ≤ Real.exp (harmonic n : ℝ) := by
    have hn' : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith [add_one_le_exp_harmonic n]
  have hfl : (0 : ℤ) ≤ ⌊Real.exp (harmonic n : ℝ) - 1⌋ :=
    Int.floor_nonneg.mpr (by linarith)
  simp only [a, Nat.cast_add, Int.toNat_of_nonneg hfl]

/--
"Conjecture: the difference sequence of A206911 consists of $2$s and $3$s."
- _Clark Kimberling_, Feb 13 2012

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
@[category research solved, AMS 11]
theorem conjecture_1 (n : ℕ) (hn : 1 ≤ n) : diff n = 2 ∨ diff n = 3 := by
  by_cases h5 : 5 ≤ n
  · have hlt1 : 1 < Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) :=
      one_lt_exp_harmonic_sub n hn
    have hlt2 : Real.exp (harmonic (n + 1) : ℝ) - Real.exp (harmonic n : ℝ) < 2 :=
      exp_harmonic_sub_lt_two n h5
    have hdiff : diff n = 1 + (⌊Real.exp (harmonic (n + 1) : ℝ) - 1⌋ -
        ⌊Real.exp (harmonic n : ℝ) - 1⌋) := by
      simp only [diff, a_cast_eq (n + 1) (by omega), a_cast_eq n hn]
      push_cast
      ring
    set x : ℝ := Real.exp (harmonic n : ℝ) - 1
    set y : ℝ := Real.exp (harmonic (n + 1) : ℝ) - 1
    have h1 : ⌊x⌋ + 1 ≤ ⌊y⌋ := by
      apply Int.le_floor.mpr
      push_cast
      linarith [Int.floor_le x]
    have h2 : ⌊y⌋ < ⌊x⌋ + 3 := by
      apply Int.floor_lt.mpr
      push_cast
      linarith [Int.lt_floor_add_one x]
    omega
  · interval_cases n
    · right; simp [diff, a_1, a_2]
    · right; simp [diff, a_2, a_3]
    · right; simp [diff, a_3, a_4]
    · left; simp [diff, a_4, a_5]

private lemma count3_add_count2 (N : ℕ) : count3 N + count2 N = N := by
  simp only [count3, count2, ← Finset.sum_add_distrib]
  have h : ∀ n ∈ Finset.range N,
      (if diff (n + 1) = 3 then 1 else 0) + (if diff (n + 1) = 2 then 1 else 0) = 1 := by
    intro n _
    rcases conjecture_1 (n + 1) (by omega) with h | h <;> simp [h]
  rw [Finset.sum_congr rfl h]
  simp

private lemma three_count3_add_two_count2 (N : ℕ) :
    3 * (count3 N : ℤ) + 2 * (count2 N : ℤ) = (a (N + 1) : ℤ) - (a 1 : ℤ) := by
  have hsum : ∑ n ∈ Finset.range N, diff (n + 1) = (a (N + 1) : ℤ) - (a 1 : ℤ) := by
    have := Finset.sum_range_sub (fun n => (a (n + 1) : ℤ)) N
    simpa [diff] using this
  rw [← hsum]
  simp only [count3, count2, Nat.cast_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun n _ => ?_
  rcases conjecture_1 (n + 1) (by omega) with h | h <;> simp [h]

private lemma harmonic_5_eq : (harmonic 5 : ℝ) = 137 / 60 := by
  norm_num [harmonic, Finset.sum_range_succ]

private lemma harmonic_10_eq : (harmonic 10 : ℝ) = 7381 / 2520 := by
  norm_num [harmonic, Finset.sum_range_succ]

/--
"Conjecture: the ratio (number of $3$s)/(number of $2$s) tends to a number between $3.5$ and $3.6$."
- _Clark Kimberling_, Feb 13 2012

Proved in the OEIS Open project, see T. Adamczewski, OEIS Open: How many conjectures can
language models turn into theorems?, [arXiv:2608.11941](https://arxiv.org/abs/2608.11941).
-/
@[category research solved, AMS 11]
theorem conjecture_2 :
    ∃ l : ℝ, 3.5 < l ∧ l < 3.6 ∧
      Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (count2 N : ℝ)) Filter.atTop (nhds l) := by
  have hu_pos : ∀ k : ℕ, 0 ≤ u (k + 1) := fun k => by
    have hlog : Real.log (((k + 1 : ℕ) : ℝ) + 1 / 2) ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) :=
      Real.log_le_log (by positivity) (by linarith)
    have hH := log_add_one_le_harmonic (k + 1)
    simp only [u]
    linarith
  have hbdd : BddBelow (Set.range (fun k : ℕ => u (k + 1))) :=
    ⟨0, by rintro _ ⟨k, rfl⟩; exact hu_pos k⟩
  set γ : ℝ := ⨅ k : ℕ, u (k + 1)
  have hu_tendsto : Filter.Tendsto (fun k : ℕ => u (k + 1)) Filter.atTop (nhds γ) :=
    tendsto_atTop_ciInf u_antitone hbdd
  -- Upper bound on exp γ via γ ≤ u 10
  have hγ_le_u10 : γ ≤ u 10 := ciInf_le hbdd 9
  have hexp_γ_lt : Real.exp γ < 41 / 23 := by
    have hexp_u10 : Real.exp (u 10) = 2 / 21 * (Real.exp 1 ^ 3 / Real.exp (179 / 2520)) := by
      simp only [u, harmonic_10_eq]
      rw [show ((10 : ℕ) : ℝ) + 1 / 2 = 21 / 2 by norm_num]
      rw [Real.exp_sub, Real.exp_log (by norm_num : (0 : ℝ) < 21 / 2)]
      have h3 : (7381 / 2520 : ℝ) = 3 - 179 / 2520 := by norm_num
      rw [h3, Real.exp_sub, show Real.exp 3 = Real.exp 1 ^ 3 by
        rw [← Real.exp_nat_mul]; ring_nf]
      ring
    have hden : (1 : ℝ) + 179 / 2520 + (179 / 2520) ^ 2 / 2 ≤ Real.exp (179 / 2520) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 179 / 2520) 3
      simpa [Finset.sum_range_succ, Nat.factorial] using this
    have hnum : Real.exp 1 ^ 3 < (2.7182818286 : ℝ) ^ 3 := by
      gcongr
      exact Real.exp_one_lt_d9
    have hexp_pos : (0 : ℝ) < Real.exp (179 / 2520) := Real.exp_pos _
    have hdiv : Real.exp 1 ^ 3 / Real.exp (179 / 2520) <
        (2.7182818286 : ℝ) ^ 3 / (1 + 179 / 2520 + (179 / 2520) ^ 2 / 2) := by
      calc Real.exp 1 ^ 3 / Real.exp (179 / 2520)
          < (2.7182818286 : ℝ) ^ 3 / Real.exp (179 / 2520) := by gcongr
        _ ≤ (2.7182818286 : ℝ) ^ 3 / (1 + 179 / 2520 + (179 / 2520) ^ 2 / 2) := by gcongr
    have hval : 2 / 21 * ((2.7182818286 : ℝ) ^ 3 / (1 + 179 / 2520 + (179 / 2520) ^ 2 / 2)) <
        41 / 23 := by norm_num
    calc Real.exp γ ≤ Real.exp (u 10) := Real.exp_le_exp.mpr hγ_le_u10
      _ = 2 / 21 * (Real.exp 1 ^ 3 / Real.exp (179 / 2520)) := hexp_u10
      _ < 41 / 23 := by linarith
  -- Lower bound on exp γ via monotone v(k) = u(k) - 1/(18 k^2)
  let v : ℕ → ℝ := fun n => u n - 1 / (18 * (n : ℝ) ^ 2)
  have hv_mono : Monotone (fun k : ℕ => v (k + 1)) :=
    monotone_nat_of_le_succ fun k => by
      simp only [v]
      push_cast
      have hle := u_sub_u_succ_le (k + 1) (by omega)
      push_cast at hle
      linarith
  have hv_tendsto : Filter.Tendsto (fun k : ℕ => v (k + 1)) Filter.atTop (nhds γ) := by
    have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / (18 * ((k + 1 : ℕ) : ℝ) ^ 2))
        Filter.atTop (nhds 0) := by
      have h1 : Filter.Tendsto (fun k : ℕ => (18 : ℝ) * ((k + 1 : ℕ) : ℝ) ^ 2)
          Filter.atTop Filter.atTop := by
        refine Filter.Tendsto.const_mul_atTop (by norm_num) ?_
        have hnat : Filter.Tendsto (fun k : ℕ => ((k + 1 : ℕ) : ℝ)) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop).comp (Filter.tendsto_add_atTop_nat 1)
        exact (Filter.Tendsto.atTop_mul_atTop₀ hnat hnat).congr (fun k => by ring)
      exact tendsto_const_nhds.div_atTop h1
    simpa [v] using hu_tendsto.sub h0
  have hv5_le_γ : v 5 ≤ γ :=
    ge_of_tendsto hv_tendsto (Filter.eventually_atTop.mpr ⟨4, fun k hk => hv_mono hk⟩)
  have hexp_γ_gt : 16 / 9 < Real.exp γ := by
    have hexp_v5 : Real.exp (v 5) = 2 / 11 * (Real.exp 1 ^ 2 * Real.exp (253 / 900)) := by
      simp only [v, u, harmonic_5_eq]
      rw [show ((5 : ℕ) : ℝ) = 5 by norm_num]
      rw [show (137 / 60 : ℝ) - Real.log (5 + 1 / 2) - 1 / (18 * 5 ^ 2) =
          (2 + 253 / 900) - Real.log (11 / 2) by ring]
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (by norm_num : (0 : ℝ) < 11 / 2)]
      rw [show Real.exp 2 = Real.exp 1 ^ 2 by rw [← Real.exp_nat_mul]; ring_nf]
      ring
    have hf1 : (2.7182818283 : ℝ) ^ 2 < Real.exp 1 ^ 2 := by
      gcongr
      exact Real.exp_one_gt_d9
    have hf2 : (1 : ℝ) + 253 / 900 + (253 / 900) ^ 2 / 2 + (253 / 900) ^ 3 / 6 ≤
        Real.exp (253 / 900) := by
      have := Real.sum_le_exp_of_nonneg (by norm_num : (0 : ℝ) ≤ 253 / 900) 4
      simpa [Finset.sum_range_succ, Nat.factorial] using this
    have hprod : (2.7182818283 : ℝ) ^ 2 *
        (1 + 253 / 900 + (253 / 900) ^ 2 / 2 + (253 / 900) ^ 3 / 6) <
        Real.exp 1 ^ 2 * Real.exp (253 / 900) :=
      by
      calc (2.7182818283 : ℝ) ^ 2 * (1 + 253 / 900 + (253 / 900) ^ 2 / 2 + (253 / 900) ^ 3 / 6)
          < Real.exp 1 ^ 2 * (1 + 253 / 900 + (253 / 900) ^ 2 / 2 + (253 / 900) ^ 3 / 6) := by gcongr
        _ ≤ Real.exp 1 ^ 2 * Real.exp (253 / 900) := by gcongr
    have hval : (16 / 9 : ℝ) < 2 / 11 * ((2.7182818283 : ℝ) ^ 2 *
        (1 + 253 / 900 + (253 / 900) ^ 2 / 2 + (253 / 900) ^ 3 / 6)) := by norm_num
    calc (16 / 9 : ℝ) < Real.exp (v 5) := by rw [hexp_v5]; linarith
      _ ≤ Real.exp γ := Real.exp_le_exp.mpr hv5_le_γ
  -- Define l = (exp γ - 1) / (2 - exp γ) and verify 3.5 < l < 3.6
  refine ⟨(Real.exp γ - 1) / (2 - Real.exp γ), ?_, ?_, ?_⟩
  · rw [lt_div_iff₀ (by linarith)]
    linarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith
  · -- Prove Tendsto (count3 N / count2 N) -> (exp γ - 1) / (2 - exp γ)
    have hexp_ratio : Filter.Tendsto
        (fun N : ℕ => Real.exp (harmonic (N + 1) : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.exp γ)) := by
      have heu : Filter.Tendsto (fun N : ℕ => Real.exp (u (N + 1)))
          Filter.atTop (nhds (Real.exp γ)) :=
        (Real.continuous_exp.tendsto γ).comp hu_tendsto
      have hlin : Filter.Tendsto (fun N : ℕ => ((N : ℝ) + 3 / 2) / (N : ℝ))
          Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun N : ℕ => (3 / 2 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        have h1 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) + (3 / 2 : ℝ) / (N : ℝ))
            Filter.atTop (nhds 1) := by simpa using tendsto_const_nhds.add h0
        refine h1.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
        have hN' : (N : ℝ) ≠ 0 := by positivity
        field_simp
      have hmul : Filter.Tendsto
          (fun N : ℕ => Real.exp (u (N + 1)) * (((N : ℝ) + 3 / 2) / (N : ℝ)))
          Filter.atTop (nhds (Real.exp γ)) := by
        simpa using heu.mul hlin
      refine hmul.congr' (Filter.eventually_atTop.mpr ⟨1, fun N _ => ?_⟩)
      have hH : (harmonic (N + 1) : ℝ) = u (N + 1) + Real.log ((N : ℝ) + 3 / 2) := by
        simp only [u]
        push_cast
        have : (N : ℝ) + 1 + 1 / 2 = (N : ℝ) + 3 / 2 := by ring
        rw [this]
        ring
      dsimp only
      rw [hH, Real.exp_add, Real.exp_log (by positivity)]
      ring
    have hfl_ratio : Filter.Tendsto
        (fun N : ℕ => ((⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℤ) : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.exp γ)) := by
      have hlo : Filter.Tendsto
          (fun N : ℕ => (Real.exp (harmonic (N + 1) : ℝ) - 2) / (N : ℝ))
          Filter.atTop (nhds (Real.exp γ)) := by
        have h0 : Filter.Tendsto (fun N : ℕ => (2 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [sub_div] using hexp_ratio.sub h0
      have hhi : Filter.Tendsto
          (fun N : ℕ => (Real.exp (harmonic (N + 1) : ℝ) - 1) / (N : ℝ))
          Filter.atTop (nhds (Real.exp γ)) := by
        have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
        simpa [sub_div] using hexp_ratio.sub h0
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlo hhi
        (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
        (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      · exact div_le_div_of_nonneg_right
          (by linarith [Int.lt_floor_add_one (Real.exp (harmonic (N + 1) : ℝ) - 1)])
          (by positivity)
      · exact div_le_div_of_nonneg_right
          (Int.floor_le (Real.exp (harmonic (N + 1) : ℝ) - 1))
          (by positivity)
    have hc3_eq : ∀ N : ℕ, (count3 N : ℝ) =
        ((⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℤ) : ℝ) - (N : ℝ) - 1 := fun N => by
      have h1 : (count3 N : ℤ) + (count2 N : ℤ) = (N : ℤ) := by
        exact_mod_cast count3_add_count2 N
      have h2 := three_count3_add_two_count2 N
      have ha1 : (a 1 : ℤ) = 2 := by exact_mod_cast a_1
      have haN := a_cast_eq (N + 1) (by omega)
      have hc3z : (count3 N : ℤ) = ⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ - (N : ℤ) - 1 := by
        push_cast at haN
        linarith
      exact_mod_cast hc3z
    have hc2_eq : ∀ N : ℕ, (count2 N : ℝ) =
        2 * (N : ℝ) + 1 - ((⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℤ) : ℝ) := fun N => by
      have h1 : (count3 N : ℝ) + (count2 N : ℝ) = (N : ℝ) := by
        exact_mod_cast count3_add_count2 N
      linarith [hc3_eq N]
    have hc3_tendsto : Filter.Tendsto (fun N : ℕ => (count3 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.exp γ - 1)) := by
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlim : Filter.Tendsto
          (fun N : ℕ => ((⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℤ) : ℝ) / (N : ℝ) - 1 - 1 / (N : ℝ))
          Filter.atTop (nhds (Real.exp γ - 1)) := by
        simpa using (hfl_ratio.sub tendsto_const_nhds).sub h0
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN' : (N : ℝ) ≠ 0 := by positivity
      dsimp only
      rw [hc3_eq N]
      field_simp
    have hc2_tendsto : Filter.Tendsto (fun N : ℕ => (count2 N : ℝ) / (N : ℝ))
        Filter.atTop (nhds (2 - Real.exp γ)) := by
      have h0 : Filter.Tendsto (fun N : ℕ => (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
      have hlim : Filter.Tendsto
          (fun N : ℕ => (2 : ℝ) + 1 / (N : ℝ) -
            ((⌊Real.exp (harmonic (N + 1) : ℝ) - 1⌋ : ℤ) : ℝ) / (N : ℝ))
          Filter.atTop (nhds (2 - Real.exp γ)) := by
        simpa using (tendsto_const_nhds.add h0).sub hfl_ratio
      refine hlim.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
      have hN' : (N : ℝ) ≠ 0 := by positivity
      dsimp only
      rw [hc2_eq N]
      field_simp
    have hdiv := hc3_tendsto.div hc2_tendsto (by linarith)
    refine hdiv.congr' (Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩)
    have hN' : (N : ℝ) ≠ 0 := by positivity
    dsimp only
    exact div_div_div_cancel_right₀ hN' _ _

end OeisA206911