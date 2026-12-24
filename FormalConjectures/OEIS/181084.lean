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
# Hanna's exponential series for $\binom{n}{k}^{n+k+1}$

The sequence lists the coefficients of
$$\exp\Bigl(\sum_{n \ge 1} \Bigl[\sum_{k=0}^{n} \binom{n}{k}^{n+k+1} x^k\Bigr]
  \frac{x^n}{n}\Bigr).$$

*References:*
- [A181084](https://oeis.org/A181084), Paul D. Hanna, 2010.
-/

@[expose] public section

namespace OeisA181084

open PowerSeries

/-- The series $\sum_{n \ge 1} \bigl[\sum_{k \ge 0} f(n,k)\,x^k\bigr] \frac{x^n}{n}$ over
$\mathbb{Q}$. Its coefficient of $x^m$ is $\sum_{n=1}^{m} f(n, m-n)/n$. -/
noncomputable def hannaLog (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ :=
  mk fun m => ∑ n ∈ Finset.Icc 1 m, (f n (m - n) : ℚ) / n

/-- The series $\exp\Bigl(\sum_{n \ge 1} \bigl[\sum_{k \ge 0} f(n,k)\,x^k\bigr]
\frac{x^n}{n}\Bigr)$ over $\mathbb{Q}$. -/
noncomputable def hannaExp (f : ℕ → ℕ → ℤ) : ℚ⟦X⟧ := subst (hannaLog f) (exp ℚ)

/-- The coefficients of
$\exp\bigl(\sum_{n \ge 1} [\sum_{k=0}^{n} \binom{n}{k}^{n+k+1} x^k] x^n/n\bigr)$. -/
noncomputable def a (m : ℕ) : ℚ :=
  coeff m (hannaExp fun n k => if k ≤ n then (n.choose k : ℤ) ^ (n + k + 1) else 0)

@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  have h0 : MvPowerSeries.constantCoeff
      (hannaLog fun n k => if k ≤ n then (n.choose k : ℤ) ^ (n + k + 1) else 0) = 0 := by
    change constantCoeff _ = 0
    simp [hannaLog, ← coeff_zero_eq_constantCoeff_apply]
  rw [a, hannaExp, coeff_zero_eq_constantCoeff_apply]
  change MvPowerSeries.constantCoeff _ = 1
  rw [constantCoeff_subst (HasSubst.of_constantCoeff_zero h0), finsum_eq_single _ (0 : ℕ)]
  · simp
  · intro d hd
    simp [map_pow, h0, zero_pow hd]

@[category API, AMS 11]
private lemma coeff_subst_exp_eq_sum {L : ℚ⟦X⟧} (h0 : constantCoeff L = 0) (n : ℕ) :
    coeff n (subst L (exp ℚ)) =
      ∑ d ∈ Finset.range (n + 1), (1 / (d.factorial : ℚ)) * coeff n (L ^ d) := by
  rw [coeff_subst' (.of_constantCoeff_zero' h0),
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun d hd ↦ ?_]
  · simp [coeff_exp]
  · by_contra h
    refine hd ?_
    dsimp only
    rw [coeff_of_lt_order n ((Nat.cast_lt.2 (by simpa using h)).trans_le
      (le_order_pow_of_constantCoeff_eq_zero d h0)), smul_zero]

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  rw [a, hannaExp, coeff_subst_exp_eq_sum (by simp [hannaLog])]
  simp [Finset.sum_range_succ, hannaLog]

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  rw [a, hannaExp, coeff_subst_exp_eq_sum (by simp [hannaLog])]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, hannaLog,
    Finset.sum_Icc_succ_top]
  norm_num

@[category test, AMS 11]
theorem a_3 : a 3 = 10 := by
  rw [a, hannaExp, coeff_subst_exp_eq_sum (by simp [hannaLog])]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ, hannaLog,
    Finset.sum_Icc_succ_top]
  norm_num

@[category test, AMS 11]
theorem a_4 : a 4 = 92 := by
  rw [a, hannaExp]
  set L := hannaLog fun n k => if k ≤ n then (n.choose k : ℤ) ^ (n + k + 1) else 0
  have h0 : constantCoeff L = 0 := by simp [L, hannaLog]
  have hc0 : coeff 0 L = 0 := by simp [L, hannaLog]
  have hc1 : coeff 1 L = 1 := by simp [L, hannaLog]
  have hc2 : coeff 2 L = 3 / 2 := by simp [L, hannaLog, Finset.sum_Icc_succ_top]; norm_num
  have hc3 : coeff 3 L = 25 / 3 := by simp [L, hannaLog, Finset.sum_Icc_succ_top]; norm_num
  have hc4 : coeff 4 L = 327 / 4 := by simp [L, hannaLog, Finset.sum_Icc_succ_top]; norm_num
  rw [coeff_subst_exp_eq_sum h0]
  simp [Finset.sum_range_succ, pow_succ, coeff_mul, Finset.Nat.antidiagonal_succ,
    hc0, hc1, hc2, hc3, hc4]
  norm_num

/--
"Conjecture: this sequence consists entirely of integers."
- Paul D. Hanna, Oct 28 2010.

Proved in Lean in
[the-omega-institute/trureturing](https://github.com/the-omega-institute/trureturing/blob/710a79fb947375958b6ba56de080a0a961bf9786/D5/S1/Recurrence/Algebraic/HannaA181084Integrality.lean)
on November 13, 2026. The linked formal proof is an independent proof by Wentao Li, with AI
assistance.
-/
@[category research solved, AMS 5 11 13, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-17-000018"]
theorem conjecture (m : ℕ) : ∃ z : ℤ, a m = z := by
  sorry

end OeisA181084

end
