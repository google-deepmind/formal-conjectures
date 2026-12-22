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
# The Second Borwein Conjecture

In 1990, Peter Borwein formulated three sign-pattern conjectures for finite $q$-products, first
published in George E. Andrews's 1995 paper [An95]. The *First Borwein Conjecture*, concerning
$prod_{k=1}^{n} (1 - q^{3k-2})(1 - q^{3k-1})$, was proved by Chen Wang [Wa22].

The **Second Borwein Conjecture** remains open: for every integer $n ge 1$, in the polynomial
$$P_n(q) = prod_{k=1}^{n} (1 - q^{3k-2})^2 (1 - q^{3k-1})^2 in mathbb{Z}[q],$$
writing $P_n(q) = A_n(q^3) - q B_n(q^3) - q^2 C_n(q^3)$, all coefficients of $A_n$, $B_n$, and
$C_n$ are nonnegative. Equivalently, every coefficient $[q^m] P_n(q)$ is nonnegative when
$3 mid m$ and nonpositive when $3 
mid m$.

*References:*
- [An95] G. E. Andrews, *On a conjecture of Peter Borwein*, J. Symbolic Comput. **20** (1995),
  487–501.
- [Wa22] C. Wang, *An analytic proof of the Borwein conjecture*, Adv. Math. **394** (2022),
  108028.
-/

@[expose] public section

namespace SecondBorweinConjecture

open Polynomial

/-- The $n$-th Second Borwein polynomial
$$P_n(q) = prod_{k=1}^{n} (1 - q^{3k-2})^2 (1 - q^{3k-1})^2 in mathbb{Z}[q].$$ -/
noncomputable def secondBorweinPoly (n : ℕ) : Polynomial ℤ :=
  ∏ k ∈ Finset.Icc 1 n, (1 - X ^ (3 * k - 2)) ^ 2 * (1 - X ^ (3 * k - 1)) ^ 2

/-- **The Second Borwein Conjecture** (Peter Borwein, 1990; Andrews 1995):
For every $n ge 1$ and every $m in mathbb{N}$, the coefficient of $q^m$ in
$P_n(q) = prod_{k=1}^{n} (1 - q^{3k-2})^2 (1 - q^{3k-1})^2$ is nonnegative when $3 mid m$
and nonpositive when $3 
mid m$. -/
@[category research open, AMS 11]
theorem second_borwein_conjecture (n : ℕ) (hn : 1 ≤ n) (m : ℕ) :
    (m % 3 = 0 → 0 ≤ (secondBorweinPoly n).coeff m) ∧
    (m % 3 ≠ 0 → (secondBorweinPoly n).coeff m ≤ 0) := by
  sorry

/-- Base case: $P_0(q) = 1$. -/
@[category API, AMS 11]
theorem secondBorweinPoly_zero : secondBorweinPoly 0 = 1 := by
  simp [secondBorweinPoly]

/-- Inductive step: $P_{n+1}(q) = P_n(q) (1 - q^{3n+1})^2 (1 - q^{3n+2})^2$. -/
@[category API, AMS 11]
theorem secondBorweinPoly_succ (n : ℕ) :
    secondBorweinPoly (n + 1) =
      secondBorweinPoly n * ((1 - X ^ (3 * n + 1)) ^ 2 * (1 - X ^ (3 * n + 2)) ^ 2) := by
  unfold secondBorweinPoly
  have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
    ext k
    simp only [Finset.mem_Icc, Finset.mem_insert]
    omega
  rw [hIcc, Finset.prod_insert (by simp)]
  have h1 : 3 * (n + 1) - 2 = 3 * n + 1 := by omega
  have h2 : 3 * (n + 1) - 1 = 3 * n + 2 := by omega
  rw [h1, h2, mul_comm]

/-- For every $n$, $P_n(0) = 1$ (so the constant term is $1$). -/
@[category test, AMS 11]
theorem secondBorweinPoly_eval_zero (n : ℕ) : (secondBorweinPoly n).eval 0 = 1 := by
  induction n with
  | zero => simp [secondBorweinPoly_zero]
  | succ n ih =>
    rw [secondBorweinPoly_succ, eval_mul, ih, one_mul, eval_mul, eval_pow, eval_pow,
      eval_sub, eval_sub, eval_one, eval_pow, eval_pow, eval_X,
      zero_pow (by omega), zero_pow (by omega)]
    norm_num

/-- For every $n ge 1$, $P_n(1) = 0$ (the sum of all coefficients vanishes). -/
@[category test, AMS 11]
theorem secondBorweinPoly_eval_one (n : ℕ) (hn : 1 ≤ n) : (secondBorweinPoly n).eval 1 = 0 := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [secondBorweinPoly_succ, eval_mul, eval_mul, eval_pow, eval_sub, eval_one, eval_pow, eval_X,
    one_pow, sub_self, zero_pow (by norm_num), zero_mul, mul_zero]

/-- Explicit expansion of $P_1(q) = 1 - 2q - q^2 + 4q^3 - q^4 - 2q^5 + q^6$. -/
@[category API, AMS 11]
theorem secondBorweinPoly_one :
    secondBorweinPoly 1 =
      1 - 2 * X - X ^ 2 + 4 * X ^ 3 - X ^ 4 - 2 * X ^ 5 + X ^ 6 := by
  rw [secondBorweinPoly_succ, secondBorweinPoly_zero, one_mul]
  ring

/-- Verification of the Second Borwein Conjecture for $n = 1$. -/
@[category test, AMS 11]
theorem second_borwein_conjecture_one (m : ℕ) :
    (m % 3 = 0 → 0 ≤ (secondBorweinPoly 1).coeff m) ∧
    (m % 3 ≠ 0 → (secondBorweinPoly 1).coeff m ≤ 0) := by
  rw [secondBorweinPoly_one]
  rcases m with _ | _ | _ | _ | _ | _ | _ | m
  · simp [coeff_X]
  · simp [coeff_one, coeff_X]
  · simp [coeff_one, coeff_X]
  · simp [coeff_one, coeff_X]
  · simp [coeff_one, coeff_X]
  · simp [coeff_one, coeff_X]
  · simp [coeff_one, coeff_X]
  · have hdeg : ((1 - 2 * X - X ^ 2 + 4 * X ^ 3 - X ^ 4 - 2 * X ^ 5 + X ^ 6 : Polynomial ℤ)).coeff
        (m + 7) = 0 := by
      simp [coeff_one, coeff_X, coeff_X_pow]
    change ((m + 7) % 3 = 0 → 0 ≤ ((1 - 2 * X - X ^ 2 + 4 * X ^ 3 - X ^ 4 - 2 * X ^ 5 + X ^ 6 : Polynomial ℤ)).coeff (m + 7)) ∧
      ((m + 7) % 3 ≠ 0 → ((1 - 2 * X - X ^ 2 + 4 * X ^ 3 - X ^ 4 - 2 * X ^ 5 + X ^ 6 : Polynomial ℤ)).coeff (m + 7) ≤ 0)
    rw [hdeg]
    simp

end SecondBorweinConjecture
