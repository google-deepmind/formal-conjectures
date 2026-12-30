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
# Erdős Problem 890

*Reference:*
- [erdosproblems.com/890](https://www.erdosproblems.com/890)
- [ErSe67] Erdős, P. and Selfridge, J. L., Some problems on the prime factors of consecutive
  integers. Illinois J. Math. (1967), 428--430.
-/

@[expose] public section

open Filter Finset Real
open scoped Nat.Prime ArithmeticFunction.omega

namespace Erdos890

/-- `omegaGt k n` counts the number of distinct prime factors of `n` that are strictly
greater than `k`. -/
def omegaGt (k n : ℕ) : ℕ :=
  (n.primeFactors.filter (· > k)).card

local notation "ω_gt" => omegaGt

/--
If $\omega_k(n)$ counts the number of distinct prime factors of $n$ which are $>k$, then is it true
that, for every $k\geq 1$,
$$\liminf_{n\to \infty}\sum_{0\leq i < k}\omega_k(n+i)\leq k?$$
-/
@[category research open, question, AMS 11]
theorem erdos_890.parts.a :
    ∀ k ≥ 1, liminf (fun n ↦ (∑ i ∈ range k, (ω_gt k (n + i) : EReal))) atTop ≤ k := by
  sorry

/--
Is it true that
$$\limsup_{n\to \infty}\left(\sum_{0\leq i < k}\omega(n+i)\right) \frac{\log\log n}{\log n}=1,$$
where $\omega$ counts the number of distinct prime factors without restriction?
-/
@[category research open, question, AMS 11]
theorem erdos_890.parts.b :
    ∀ k ≥ 1, limsup (fun n ↦ (∑ i ∈ range k, (ω (n + i) : EReal)) *
      (log (log n) / log n)) atTop = 1 := by
  sorry

/--
A question of Erdős and Selfridge [ErSe67], who observe that
$\liminf_{n\to \infty}\sum_{0\leq i < k}\omega(n+i)\geq k+\pi(k)-1$ for every $k$. This follows from
Pólya's theorem that the set of $k$-smooth integers has unbounded gaps - indeed,
$n(n+1)\cdots (n+k-1)$ is divisible by all primes $\leq k$ and, provided $n$ is large, all but at
most one of $n,n+1,\ldots,n+k-1$ has a prime factor $>k$ by Pólya's theorem.
-/
@[category research solved, AMS 11]
theorem erdos_890.variants.liminf_lower_bound (k : ℕ) :
    liminf (fun n ↦ (∑ i ∈ range k, (ω (n + i) : EReal))) atTop ≥ k + π k - 1 := by
  sorry

/--
It is a classical fact that $\limsup_{n\to \infty}\omega(n)\frac{\log\log n}{\log n}=1.$
-/
@[category research solved, AMS 11]
theorem erdos_890.variants.omega_limsup :
    limsup (fun n ↦ (ω n : EReal) * (log (log n) / log n)) atTop = 1 := by
  simp only [ArithmeticFunction.cardDistinctFactors_eq_card_primeFactors,
    ← EReal.coe_natCast, ← EReal.coe_div, ← EReal.coe_mul]
  have ht := tendsto_natCast_atTop_atTop (R := ℝ)
  apply le_antisymm
  · have h := Chebyshev.isLittleO_primeCounting_mul_log_sub_theta.tendsto_div_nhds_zero
    have H := (h.comp (tendsto_log_atTop.comp ht)).const_add 1
    rw [add_zero] at H
    refine le_trans (limsup_le_limsup ?_) (EReal.tendsto_coe.mpr H).limsup_eq.le
    filter_upwards [eventually_gt_atTop 1] with n hn
    have hx := log_pos (show 1 < (n : ℝ) by exact_mod_cast hn)
    let x := log n
    have hp (p) (h : p ∈ n.primeFactors) : 0 < (p : ℝ) :=
      Nat.cast_pos.mpr (Nat.pos_of_mem_primeFactors h)
    have hsum : ∑ p ∈ n.primeFactors, log p ≤ x := by
      rw [← log_prod (fun p h ↦ (hp p h).ne')]
      apply log_le_log (prod_pos hp)
      rw [← Nat.cast_prod]
      exact_mod_cast Nat.le_of_dvd (by omega : 0 < n) n.prod_primeFactors_dvd
    have hd : ∑ p ∈ n.primeFactors, (log x - log p) ≤
        ∑ p ∈ Nat.primesLE ⌊x⌋₊, (log x - log p) := by
      refine le_trans (sum_le_sum_of_subset_of_nonpos inter_subset_left ?_)
        (sum_le_sum_of_subset_of_nonneg inter_subset_right ?_)
      · intro p h hp'
        apply sub_nonpos.mpr
        exact log_le_log hx (le_of_not_ge fun he ↦ hp' (mem_inter.mpr
          ⟨h, Nat.mem_primesLE.mpr ⟨Nat.le_floor he, Nat.prime_of_mem_primeFactors h⟩⟩))
      · intro p h _
        obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp h
        exact sub_nonneg.mpr (log_le_log (by exact_mod_cast hpr.pos)
          ((Nat.le_floor_iff hx.le).mp hle))
    simp only [sum_sub_distrib, sum_const, nsmul_eq_mul, Nat.primesLE_card_eq_primeCounting,
      ← Chebyshev.theta_eq_sum_primesLE] at hd
    simp only [EReal.coe_le_coe_iff, Function.comp_apply, id_eq, ← mul_div_assoc]
    rw [div_le_iff₀ hx, add_mul, div_mul_cancel₀ _ hx.ne']
    dsimp [x] at hd hsum
    linarith only [hd, hsum]
  · have hp : Tendsto primorial atTop atTop :=
      tendsto_atTop_mono (fun _ ↦ le_primorial_self) tendsto_id
    refine le_trans ?_ hp.limsup_comp_le_limsup
    have h := Nat.isEquivalent_log_primorial_id
    have h' := (Nat.isEquivalent_primeCounting.comp_tendsto ht).trans
      (h.div (h.log ht)).symm
    rw [Asymptotics.isEquivalent_iff_tendsto_one] at h'
    swap
    · filter_upwards [(h.symm.tendsto_atTop ht).eventually (eventually_gt_atTop 1)] with n hn
      exact div_ne_zero (zero_lt_one.trans hn).ne' (log_pos hn).ne'
    simpa [Function.comp_def, primeFactors_primorial, div_div_eq_mul_div,
      mul_div_assoc] using (EReal.tendsto_coe.mpr h').limsup_eq.ge

end Erdos890
