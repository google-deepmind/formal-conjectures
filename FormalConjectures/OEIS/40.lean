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
# The prime numbers

The $n$-th prime number $p_n$, where $p_1 = 2$.

*References:*
- [A000040](https://oeis.org/A000040)
-/

@[expose] public section

namespace OeisA40

/-- The sequence of prime numbers, with $a(0) = 0$ and $a(n) = p_n$ for $n \ge 1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 0
  | n' + 1 => Nat.nth Nat.Prime n'

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 0 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  change Nat.nth Nat.Prime 0 = 2
  exact Nat.nth_prime_zero_eq_two

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 3 := by
  change Nat.nth Nat.Prime 1 = 3
  exact Nat.nth_prime_one_eq_three

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 5 := by
  change Nat.nth Nat.Prime 2 = 5
  exact Nat.nth_prime_two_eq_five

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 7 := by
  change Nat.nth Nat.Prime 3 = 7
  exact Nat.nth_prime_three_eq_seven

open Real in
/-- Ordowski's inequality holds at arbitrarily large indices. Otherwise $\log p_n$ grows at
least linearly, contradicting the divergence of the sum of the reciprocals of the primes. -/
@[category textbook, AMS 11]
theorem exists_gt_log_log_sub_lt (N : ℕ) :
    ∃ n > N, log (log (a (n + 1) : ℝ)) - log (log (a n : ℝ)) < 1 / (n : ℝ) := by
  by_contra! h
  have hp (n : ℕ) (hn : 0 < n) : 1 < (a n : ℝ) := by
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
    exact_mod_cast (Nat.prime_nth_prime m).one_lt
  let c := log (a (N + 1) : ℝ) / ((N + 1 : ℕ) : ℝ)
  have hc : 0 < c := div_pos (log_pos (hp (N + 1) (by omega))) (by positivity)
  have bound (n : ℕ) (hn : N + 1 ≤ n) : (n : ℝ) * c ≤ log (a n : ℝ) := by
    induction n, hn using Nat.le_induction with
    | base => exact le_of_eq (mul_div_cancel₀ _ (by positivity))
    | succ n hn ih =>
      have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
      have hs := h n hn
      rw [le_sub_iff_add_le, ← exp_le_exp, exp_add,
        exp_log (log_pos (hp n (by omega))), exp_log (log_pos (hp (n + 1) (by omega)))] at hs
      rw [Nat.cast_add, Nat.cast_one]
      refine le_trans ?_ hs
      calc
        _ = (1 / (n : ℝ) + 1) * (n * c) := by field_simp; rw [add_comm]
        _ ≤ _ := mul_le_mul (add_one_le_exp _) ih (by positivity) (exp_pos _).le
  have hs : Summable fun n : ℕ ↦ (1 : ℝ) / a n := by
    refine (summable_geometric_of_lt_one (exp_pos (-c)).le
      (exp_lt_one_iff.mpr (neg_lt_zero.mpr hc))).of_norm_bounded_eventually_nat ?_
    filter_upwards [Filter.eventually_ge_atTop (N + 1)] with n hn
    rw [Real.norm_of_nonneg (by positivity), one_div, ← exp_nat_mul, mul_neg, exp_neg]
    exact inv_anti₀ (exp_pos _)
      ((le_log_iff_exp_le (zero_lt_one.trans (hp n (by omega)))).mp (bound n hn))
  apply Nat.Primes.not_summable_one_div
  have hi : Function.Injective (fun p : Nat.Primes ↦ Nat.count Nat.Prime p + 1) :=
    fun p q h ↦ Subtype.ext (Nat.count_injective p.prop q.prop (Nat.succ.inj h))
  exact (hs.comp_injective hi).congr (fun p ↦ by simp [a, Nat.nth_count p.prop])

/--
**Conjecture from Thomas Ordowski (2023)**:
$\log \log a(n+1) - \log \log a(n) < 1/n$ for $n > 0$.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) (hn : 0 < n) :
    Real.log (Real.log (a (n + 1) : ℝ)) - Real.log (Real.log (a n : ℝ)) < 1 / (n : ℝ) := by
  sorry

end OeisA40
