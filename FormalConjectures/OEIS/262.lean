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
# Sets of lists

$a(n)$ is the number of partitions of $\{1, \ldots, n\}$ into any number of lists, where a list
is an ordered subset. Its e.g.f. is $\sum_{n \ge 0} a(n) x^n/n! = \exp(x/(1-x))$.

*References:*
- [A000262](https://oeis.org/A000262), N. J. A. Sloane.
- [Ba17] P. Bala, [Integer sequences that become periodic on reduction modulo k for all
  k](https://oeis.org/A047974/a047974_1.pdf), Dec 03 2017, Theorem 1.
-/

@[expose] public section

namespace OeisA262

open PowerSeries

/-- The rational e.g.f. $\sum a(n) x^n / n!$ of an integer sequence. -/
noncomputable def egf (a : ℕ → ℤ) : ℚ⟦X⟧ :=
  PowerSeries.mk fun n => (a n : ℚ) / n.factorial

/-- $k \mid a(n + k) - a(n)$ for every $k \ge 2$ and every $n$. -/
def PeriodicModAll (a : ℕ → ℤ) : Prop :=
  ∀ n k : ℕ, 2 ≤ k → a (n + k) ≡ a n [ZMOD k]

@[category API, AMS 11]
private lemma coeff_subst_X_mul (f h : ℚ⟦X⟧) (n : ℕ) :
    coeff n (f.subst (X * h)) =
      ∑ d ∈ Finset.range (n + 1), coeff d f * coeff (n - d) (h ^ d) := by
  rw [coeff_subst' HasSubst.X'.mul_left,
    finsum_eq_sum_of_support_subset (s := Finset.range (n + 1)) _ fun d hd ↦ ?_]
  · refine Finset.sum_congr rfl fun d hd ↦ ?_
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (Finset.mem_range_succ_iff.mp hd)
    simp [mul_pow, add_comm d k, coeff_X_pow_mul]
  · by_contra hlt
    simp_all [mul_pow, coeff_X_pow_mul']

@[category API, AMS 11]
private lemma coeff_egf (a : ℕ → ℤ) (n : ℕ) : coeff n (egf a) = (a n : ℚ) / n.factorial := by
  simp [egf]

@[category API, AMS 11]
private lemma inv_one_sub_eq : ((1 - X : ℚ⟦X⟧)⁻¹) = mk 1 := by
  have h : (mk 1 : ℚ⟦X⟧) * (1 - X) = 1 := mk_one_mul_one_sub_eq_one ℚ
  calc ((1 - X : ℚ⟦X⟧)⁻¹) = mk 1 * (1 - X) * (1 - X)⁻¹ := by rw [h, one_mul]
    _ = mk 1 := by rw [mul_assoc, PowerSeries.mul_inv_cancel _ (by simp), mul_one]

@[category API, AMS 11]
private lemma coeff_g_pow (d n : ℕ) :
    coeff n (((1 - X : ℚ⟦X⟧)⁻¹) ^ (d + 1)) = ((n + d).choose d : ℚ) := by
  rw [inv_one_sub_eq]
  have e := congrArg (coeff n) (mk_one_pow_eq_mk_choose_add ℚ d)
  rw [coeff_mk] at e
  rw [e, add_comm]

@[category test, AMS 11]
theorem a_0 (a : ℕ → ℤ) (h : egf a = (exp ℚ).subst (X * (1 - X)⁻¹)) : a 0 = 1 := by
  have hc := congrArg (coeff 0) h
  rw [coeff_subst_X_mul, coeff_egf] at hc
  simp [coeff_exp] at hc
  exact_mod_cast hc

@[category test, AMS 11]
theorem a_1 (a : ℕ → ℤ) (h : egf a = (exp ℚ).subst (X * (1 - X)⁻¹)) : a 1 = 1 := by
  have hc := congrArg (coeff 1) h
  rw [coeff_subst_X_mul, coeff_egf] at hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_exp, pow_zero, Nat.factorial,
    coeff_one, coeff_g_pow] at hc
  norm_num at hc
  exact_mod_cast hc

@[category test, AMS 11]
theorem a_2 (a : ℕ → ℤ) (h : egf a = (exp ℚ).subst (X * (1 - X)⁻¹)) : a 2 = 3 := by
  have hc := congrArg (coeff 2) h
  rw [coeff_subst_X_mul, coeff_egf] at hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_exp, pow_zero, Nat.factorial,
    coeff_one, coeff_g_pow, Nat.reduceSub, Nat.reduceAdd, Nat.choose] at hc
  norm_num at hc
  have key : (a 2 : ℚ) = 3 := by linarith
  exact_mod_cast key

@[category test, AMS 11]
theorem a_3 (a : ℕ → ℤ) (h : egf a = (exp ℚ).subst (X * (1 - X)⁻¹)) : a 3 = 13 := by
  have hc := congrArg (coeff 3) h
  rw [coeff_subst_X_mul, coeff_egf] at hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_exp, pow_zero, Nat.factorial,
    coeff_one, coeff_g_pow, Nat.reduceSub, Nat.reduceAdd, Nat.choose] at hc
  norm_num at hc
  have key : (a 3 : ℚ) = 13 := by linarith
  exact_mod_cast key

@[category test, AMS 11]
theorem a_4 (a : ℕ → ℤ) (h : egf a = (exp ℚ).subst (X * (1 - X)⁻¹)) : a 4 = 73 := by
  have hc := congrArg (coeff 4) h
  rw [coeff_subst_X_mul, coeff_egf] at hc
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, coeff_exp, pow_zero, Nat.factorial,
    coeff_one, coeff_g_pow, Nat.reduceSub, Nat.reduceAdd, Nat.choose] at hc
  norm_num at hc
  have key : (a 4 : ℚ) = 73 := by linarith
  exact_mod_cast key

/--
Bala's Theorem 1 [Ba17]: if $\sum a(n) x^n/n! = F(x)\exp(x G(x))$ with $F, G \in \mathbb{Z}[[x]]$
and $G(0) = 1$, then $a(n + k) \equiv a(n) \pmod k$ for all $n$ and $k$.

Formal proof by Wentao Li, with AI assistance. It follows Bala's recurrence argument [Ba17].
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000009"]
theorem bala_theorem1 :
    ∀ F G : ℤ⟦X⟧, constantCoeff G = 1 → ∀ a : ℕ → ℤ,
      egf a = map (Int.castRingHom ℚ) F * (exp ℚ).subst (X * map (Int.castRingHom ℚ) G) →
        ∀ n k : ℕ, a (n + k) ≡ a n [ZMOD k] := by
  sorry

/--
"We conjecture that for k = 2,3,4,..., the difference a(n+k) - a(n) is divisible by k: if true,
then for each k the sequence a(n) taken modulo k is periodic with period dividing k."
- Peter Bala, Nov 14 2017.

The theorem states that $\exp(x/(1-x))$ has a unique integer coefficient sequence and that this
sequence satisfies the conjecture. Bala proved the conjecture [Ba17]. Formal proof by Wentao Li,
with AI assistance, from Bala's Theorem 1 with $F = 1$ and $G = 1/(1-x)$. Ahaan Kallat gave an
independent Lean proof of the congruence by a different route, in
[ahaankallat/congruence-phenomena-higher-order-lean](https://github.com/ahaankallat/congruence-phenomena-higher-order-lean/tree/8ca3c4250c58f47eadabd82bcd5650f3d0632d7b).
-/
@[category research solved, AMS 5 11, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-11-14-000009"]
theorem conjecture :
    (∃! a : ℕ → ℤ, egf a = (exp ℚ).subst (X * (1 - X)⁻¹)) ∧
      ∀ a : ℕ → ℤ, egf a = (exp ℚ).subst (X * (1 - X)⁻¹) → PeriodicModAll a := by
  sorry

end OeisA262
