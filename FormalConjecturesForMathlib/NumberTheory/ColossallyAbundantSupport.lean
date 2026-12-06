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

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Defs
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.IntervalCases
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Tauto

/-!
# Prime-Support Reductions and Euler-Product Bounds for Divisor Sums

This file proves unconditional multiplicative-stratum bounds for $\sigma_1(n)$ used in reductions of
Robin's and Lagarias's criteria to colossally abundant numbers (Alaoglu and Erdős 1944; Robin 1984;
Lagarias 2002):

1. `sigma_one_le_mul_prod_primeFactors`: Euler-product upper bound
   $\sigma_1(m) \le m \prod_{p \in m.\text{primeFactors}} \frac{p}{p - 1}$ for $m \ne 0$.
2. `prod_prime_ratio_le_of_card_le_four`: for any finite set $S$ of at most $4$ primes,
   $\prod_{p \in S} \frac{p}{p - 1} \le \frac{35}{8}$.
3. `absent_prime_rpow_le`, `present_prime_rpow_ge`, and `prime_mem_primeFactors_of_lt`: variational
   inequalities for maximizers of $k \mapsto \sigma_1(k) / k^{1 + \varepsilon}$, proving downward
   consecutive-prime closure of `m.primeFactors` (so no odd integer $m > 2$ or prime-gapped integer
   can maximize $\sigma_1(k) / k^{1 + \varepsilon}$).
-/

@[expose] public section

namespace ColossallyAbundantSupport

open Real Finset
open scoped ArithmeticFunction.sigma BigOperators

/-- Recurrence $\sigma_1(p^{d+1}) = p \, \sigma_1(p^d) + 1$ for prime powers. -/
theorem sigma_prime_pow_succ_eq {p d : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (d + 1)) = p * σ 1 (p ^ d) + 1 := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp, ArithmeticFunction.sigma_apply_prime_pow hp]
  simp only [mul_one]
  rw [Finset.sum_range_succ' (fun i => p ^ i) (d + 1), pow_zero, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pow_succ']

/-- Coarse multiplicative upper bound $\sigma_1(p^{d+1}) \le (p + 1) \sigma_1(p^d)$ for primes. -/
theorem sigma_prime_pow_succ_le {p d : ℕ} (hp : p.Prime) :
    σ 1 (p ^ (d + 1)) ≤ (p + 1) * σ 1 (p ^ d) := by
  have h1 : 1 ≤ σ 1 (p ^ d) :=
    Nat.one_le_iff_ne_zero.mpr
      (ArithmeticFunction.sigma_pos 1 (p ^ d) (pow_ne_zero d hp.ne_zero)).ne'
  rw [sigma_prime_pow_succ_eq hp]
  nlinarith

/-- Euler-product upper bound $\sigma_1(m) \le m \prod_{p \mid m} \frac{p}{p - 1}$ for $m \ne 0$. -/
theorem sigma_one_le_mul_prod_primeFactors {m : ℕ} (hm : m ≠ 0) :
    (σ 1 m : ℝ) ≤ (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by
  have hs : σ 1 m = ∏ p ∈ m.primeFactors,
      (∑ i ∈ Finset.range (m.factorization p + 1), p ^ i) := by
    rw [ArithmeticFunction.sigma_one_apply, Nat.sum_divisors hm]
  have hsR : (σ 1 m : ℝ) = ∏ p ∈ m.primeFactors,
      (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) := by
    rw [hs]; push_cast; rfl
  have hm_eq : (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) = (m : ℝ) := by
    exact_mod_cast (Nat.prod_primeFactors_pow_factorization hm).symm
  calc
    (σ 1 m : ℝ) = ∏ p ∈ m.primeFactors,
        (∑ i ∈ Finset.range (m.factorization p + 1), (p : ℝ) ^ i) := hsR
    _ ≤ ∏ p ∈ m.primeFactors,
        ((p : ℝ) ^ m.factorization p * ((p : ℝ) / ((p : ℝ) - 1))) := by
      refine Finset.prod_le_prod (fun _ _ => by positivity) fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      rw [← mul_div_assoc, le_div_iff₀ (by linarith), geom_sum_mul, pow_succ]
      linarith
    _ = (∏ p ∈ m.primeFactors, (p : ℝ) ^ m.factorization p) *
          (∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1))) := Finset.prod_mul_distrib
    _ = (m : ℝ) * ∏ p ∈ m.primeFactors, ((p : ℝ) / ((p : ℝ) - 1)) := by rw [hm_eq]

private lemma prime_ge_eleven_of_not_mem_small {p : ℕ} (hp : p.Prime)
    (hout : p ∉ ({2, 3, 5, 7} : Finset ℕ)) : 11 ≤ p := by
  by_contra! hlt
  interval_cases p <;> revert hp hout <;> decide

/-- Every finite set $S$ of at most four primes satisfies
$\prod_{p \in S} \frac{p}{p - 1} \le \frac{35}{8}$. -/
theorem prod_prime_ratio_le_of_card_le_four {S : Finset ℕ} (hprime : ∀ p ∈ S, p.Prime)
    (hcard : S.card ≤ 4) :
    ∏ p ∈ S, ((p : ℝ) / ((p : ℝ) - 1)) ≤ (35 : ℝ) / 8 := by
  let B : Finset ℕ := {2, 3, 5, 7}
  let f : ℕ → ℝ := fun p => (p : ℝ) / ((p : ℝ) - 1)
  have hBcard : B.card = 4 := by decide
  have hc1 : (S \ B).card + (S ∩ B).card = S.card := Finset.card_sdiff_add_card_inter S B
  have hc2 : (B \ S).card + (B ∩ S).card = B.card := Finset.card_sdiff_add_card_inter B S
  have hcomm : S ∩ B = B ∩ S := Finset.inter_comm S B
  have hrcard : (S \ B).card ≤ (B \ S).card := by
    rw [hcomm] at hc1; omega
  have hsdiff_upper : ∏ p ∈ S \ B, f p ≤ (11 / 10 : ℝ) ^ (S \ B).card := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod ?_ ?_
    · intro p hp
      have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (Finset.mem_sdiff.mp hp).1).two_le
      exact div_nonneg (by linarith) (by linarith)
    · intro p hp
      obtain ⟨hpS, hpB⟩ := Finset.mem_sdiff.mp hp
      have hp11 : (11 : ℝ) ≤ p := by
        exact_mod_cast prime_ge_eleven_of_not_mem_small (hprime p hpS) hpB
      dsimp [f]
      rw [div_le_iff₀ (by linarith)]; linarith
  have hsdiff_lower : (7 / 6 : ℝ) ^ (B \ S).card ≤ ∏ q ∈ B \ S, f q := by
    rw [← Finset.prod_const]
    refine Finset.prod_le_prod (fun _ _ => by norm_num) fun q hq => ?_
    have hqB : q ∈ B := (Finset.mem_sdiff.mp hq).1
    simp only [B, Finset.mem_insert, Finset.mem_singleton] at hqB
    rcases hqB with rfl | rfl | rfl | rfl <;> norm_num [f]
  have hpow_step : (11 / 10 : ℝ) ^ (S \ B).card ≤ (7 / 6 : ℝ) ^ (B \ S).card := by
    calc
      (11 / 10 : ℝ) ^ (S \ B).card ≤ (7 / 6 : ℝ) ^ (S \ B).card :=
        pow_le_pow_left₀ (by norm_num) (by norm_num) _
      _ ≤ (7 / 6 : ℝ) ^ (B \ S).card := pow_le_pow_right₀ (by norm_num) hrcard
  have hinter_nonneg : 0 ≤ ∏ p ∈ S ∩ B, f p := by
    refine Finset.prod_nonneg fun p hp => ?_
    have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast (hprime p (Finset.mem_inter.mp hp).1).two_le
    exact div_nonneg (by linarith) (by linarith)
  have hs_eq : S \ (S ∩ B) = S \ B := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hb_eq : B \ (B ∩ S) = B \ S := by
    ext x; simp only [Finset.mem_sdiff, Finset.mem_inter]; tauto
  have hS_split : (∏ p ∈ S \ B, f p) * (∏ p ∈ S ∩ B, f p) = ∏ p ∈ S, f p := by
    have h := Finset.prod_sdiff (f := f) (Finset.inter_subset_left (s₁ := S) (s₂ := B))
    rwa [hs_eq] at h
  have hB_split : (∏ q ∈ B \ S, f q) * (∏ q ∈ B ∩ S, f q) = ∏ q ∈ B, f q := by
    have h := Finset.prod_sdiff (f := f) (Finset.inter_subset_left (s₁ := B) (s₂ := S))
    rwa [hb_eq] at h
  have hB_val : ∏ q ∈ B, f q = (35 : ℝ) / 8 := by norm_num [B, f]
  calc
    ∏ p ∈ S, f p = (∏ p ∈ S \ B, f p) * (∏ p ∈ S ∩ B, f p) := hS_split.symm
    _ ≤ (∏ q ∈ B \ S, f q) * (∏ p ∈ S ∩ B, f p) :=
      mul_le_mul_of_nonneg_right (hsdiff_upper.trans (hpow_step.trans hsdiff_lower)) hinter_nonneg
    _ = (∏ q ∈ B \ S, f q) * (∏ q ∈ B ∩ S, f q) := by rw [hcomm]
    _ = ∏ q ∈ B, f q := hB_split
    _ = (35 : ℝ) / 8 := hB_val

/-- Every nonzero integer $m$ with at most four distinct prime factors satisfies
$\sigma_1(m) \le \frac{35}{8} m$. -/
theorem sigma_one_le_thirty_five_eighths_of_card_primeFactors_le_four {m : ℕ} (hm : m ≠ 0)
    (hcard : m.primeFactors.card ≤ 4) :
    (σ 1 m : ℝ) ≤ (35 / 8 : ℝ) * m := by
  have hmpos : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have h1 := sigma_one_le_mul_prod_primeFactors hm
  have h2 := prod_prime_ratio_le_of_card_le_four
    (fun p hp => Nat.prime_of_mem_primeFactors hp) hcard
  linarith [mul_le_mul_of_nonneg_left h2 hmpos]

/-- If a prime $p$ does not divide $m > 0$ and $m$ maximizes $k \mapsto \sigma_1(k) / k^{1 + e}$,
then $p + 1 \le p^{1 + e}$. -/
theorem absent_prime_rpow_le {m p : ℕ} {e : ℝ} (hm : 0 < m) (hp : p.Prime)
    (hout : p ∉ m.primeFactors)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    ((p : ℝ) + 1) ≤ (p : ℝ) * (p : ℝ) ^ e := by
  have hndvd : ¬ p ∣ m := fun hd => hout (Nat.mem_primeFactors.mpr ⟨hp, hd, hm.ne'⟩)
  have hcop : m.Coprime p := (hp.coprime_iff_not_dvd.mpr hndvd).symm
  have hsig_mul : σ 1 (m * p) = σ 1 m * (p + 1) := by
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop]
    have hsp : σ 1 (p ^ 1) = p + 1 := by
      rw [ArithmeticFunction.sigma_apply_prime_pow hp]
      simp [Finset.sum_range_succ]
      omega
    simpa using congrArg (σ 1 m * ·) hsp
  have hstep := hmax (m * p) (mul_pos hm hp.pos)
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast hm
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hsm_pos : (0 : ℝ) < σ 1 m := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 m hm.ne')
  have hme_pos : (0 : ℝ) < (m : ℝ) ^ e := rpow_pos_of_pos hm_pos e
  have hpe_pos : (0 : ℝ) < (p : ℝ) ^ e := rpow_pos_of_pos hp_pos e
  rw [hsig_mul, Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
      mul_rpow hm_pos.le hp_pos.le] at hstep
  have hrew : ((σ 1 m : ℝ) * ((p : ℝ) + 1)) / ((m : ℝ) * p) / ((m : ℝ) ^ e * (p : ℝ) ^ e) =
      ((σ 1 m : ℝ) / m / (m : ℝ) ^ e) * (((p : ℝ) + 1) / ((p : ℝ) * (p : ℝ) ^ e)) := by
    field_simp
  rw [hrew] at hstep
  have hbase_pos : 0 < (σ 1 m : ℝ) / m / (m : ℝ) ^ e := by positivity
  have hdiv : ((p : ℝ) + 1) / ((p : ℝ) * (p : ℝ) ^ e) ≤ 1 := by nlinarith
  exact (div_le_one (mul_pos hp_pos hpe_pos)).mp hdiv

/-- If a prime $q$ divides $m > 0$ and $m$ maximizes $k \mapsto \sigma_1(k) / k^{1 + e}$, then
$q^{1 + e} \le q + 1$. -/
theorem present_prime_rpow_ge {m q : ℕ} {e : ℝ} (hm : 0 < m) (hq_mem : q ∈ m.primeFactors)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    (q : ℝ) * (q : ℝ) ^ e ≤ (q : ℝ) + 1 := by
  have hq : q.Prime := Nat.prime_of_mem_primeFactors hq_mem
  have hc_ne : m.factorization q ≠ 0 :=
    Finsupp.mem_support_iff.mp (by rwa [Nat.support_factorization])
  obtain ⟨d, hc⟩ := Nat.exists_eq_succ_of_ne_zero hc_ne
  set r := m / q ^ (d + 1)
  have hdvd : q ^ (d + 1) ∣ m := by simpa [hc] using Nat.ordProj_dvd m q
  have hm_eq : q ^ (d + 1) * r = m := Nat.mul_div_cancel' hdvd
  have hcop_q : q.Coprime r := by simpa [r, hc] using Nat.coprime_ordCompl hq hm.ne'
  have hcop_succ : (q ^ (d + 1)).Coprime r := hcop_q.pow_left (d + 1)
  have hcop_d : (q ^ d).Coprime r := hcop_q.pow_left d
  have hr_pos : 0 < r := by
    refine Nat.pos_of_ne_zero fun hrz => ?_
    have : q ^ (d + 1) * r = 0 := by rw [hrz, mul_zero]
    omega
  set sub := q ^ d * r
  have hsig_m : σ 1 m = σ 1 (q ^ (d + 1)) * σ 1 r := by
    rw [← hm_eq,
      (ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_succ]
  have hsig_sub : σ 1 sub = σ 1 (q ^ d) * σ 1 r := by
    dsimp [sub]
    rw [(ArithmeticFunction.isMultiplicative_sigma (k := 1)).map_mul_of_coprime hcop_d]
  have hsub_pos : 0 < sub := mul_pos (pow_pos hq.pos d) hr_pos
  have hmq_eq : sub * q = m := by
    calc
      sub * q = (q ^ d * q) * r := by dsimp [sub]; ring
      _ = q ^ (d + 1) * r := by rw [← pow_succ]
      _ = m := hm_eq
  have hstep := hmax sub hsub_pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast hq.pos
  have hsubR_pos : (0 : ℝ) < sub := by exact_mod_cast hsub_pos
  have hsr_pos : (0 : ℝ) < σ 1 r := by exact_mod_cast (ArithmeticFunction.sigma_pos 1 r hr_pos.ne')
  have hsd_pos : (0 : ℝ) < σ 1 (q ^ d) := by
    exact_mod_cast (ArithmeticFunction.sigma_pos 1 (q ^ d) (pow_ne_zero d hq.ne_zero))
  have hsub_e_pos : (0 : ℝ) < (sub : ℝ) ^ e := rpow_pos_of_pos hsubR_pos e
  have hqe_pos : (0 : ℝ) < (q : ℝ) ^ e := rpow_pos_of_pos hq_pos e
  rw [← hmq_eq, hsig_sub] at hstep
  have hsig_m' : σ 1 (sub * q) = σ 1 (q ^ (d + 1)) * σ 1 r := by rw [hmq_eq, hsig_m]
  rw [hsig_m', Nat.cast_mul (σ 1 (q ^ d)) (σ 1 r), Nat.cast_mul (σ 1 (q ^ (d + 1))) (σ 1 r),
      Nat.cast_mul sub q, mul_rpow hsubR_pos.le hq_pos.le] at hstep
  have hrew1 : ((σ 1 (q ^ d) : ℝ) * σ 1 r) / (sub : ℝ) / ((sub : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) * (σ 1 (q ^ d) : ℝ) := by
    field_simp
  have hrew2 : ((σ 1 (q ^ (d + 1)) : ℝ) * σ 1 r) / ((sub : ℝ) * q) /
      (((sub : ℝ) ^ e) * (q : ℝ) ^ e) =
      ((σ 1 r : ℝ) / (sub : ℝ) / ((sub : ℝ) ^ e)) *
        ((σ 1 (q ^ (d + 1)) : ℝ) / ((q : ℝ) * (q : ℝ) ^ e)) := by
    field_simp
  rw [hrew1, hrew2] at hstep
  have hfac_pos : 0 < (σ 1 r : ℝ) / ((q ^ d * r : ℕ) : ℝ) / (((q ^ d * r : ℕ) : ℝ) ^ e) := by
    positivity
  have hdiv : (σ 1 (q ^ d) : ℝ) ≤ (σ 1 (q ^ (d + 1)) : ℝ) / ((q : ℝ) * (q : ℝ) ^ e) := by
    nlinarith
  have hmul : (σ 1 (q ^ d) : ℝ) * ((q : ℝ) * (q : ℝ) ^ e) ≤ (σ 1 (q ^ (d + 1)) : ℝ) :=
    (le_div_iff₀ (mul_pos hq_pos hqe_pos)).mp hdiv
  have hsucc : (σ 1 (q ^ (d + 1)) : ℝ) ≤ ((q : ℝ) + 1) * (σ 1 (q ^ d) : ℝ) := by
    exact_mod_cast sigma_prime_pow_succ_le hq
  nlinarith

/-- **Consecutive-prime support of colossally abundant maximizers:** if $m > 0$ maximizes
$k \mapsto \sigma_1(k) / (k \cdot k^e)$ for some $e > 0$, then for any $q \in m.\text{primeFactors}$
and prime $p < q$, we have $p \in m.\text{primeFactors}$ as well. -/
theorem prime_mem_primeFactors_of_lt {m p q : ℕ} {e : ℝ} (hm : 0 < m) (he : 0 < e)
    (hp : p.Prime) (hq_mem : q ∈ m.primeFactors) (hpq : p < q)
    (hmax : ∀ k : ℕ, 0 < k → (σ 1 k : ℝ) / k / (k : ℝ) ^ e ≤ (σ 1 m : ℝ) / m / (m : ℝ) ^ e) :
    p ∈ m.primeFactors := by
  by_contra hout
  have habs := absent_prime_rpow_le hm hp hout hmax
  have hpres := present_prime_rpow_ge hm hq_mem hmax
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast hp.pos
  have hq_pos : (0 : ℝ) < q := by exact_mod_cast (Nat.prime_of_mem_primeFactors hq_mem).pos
  have hpqR : (p : ℝ) < q := by exact_mod_cast hpq
  have hpe_lt : (p : ℝ) ^ e < (q : ℝ) ^ e := rpow_lt_rpow hp_pos.le hpqR he
  have hrat_p : 1 + 1 / (p : ℝ) ≤ (p : ℝ) ^ e := by
    rw [one_add_div hp_pos.ne', div_le_iff₀ hp_pos]; linarith
  have hrat_q : (q : ℝ) ^ e ≤ 1 + 1 / (q : ℝ) := by
    rw [one_add_div hq_pos.ne', le_div_iff₀ hq_pos]; linarith
  have hinv_gt : 1 / (q : ℝ) < 1 / (p : ℝ) := one_div_lt_one_div_of_lt hp_pos hpqR
  linarith

end ColossallyAbundantSupport
