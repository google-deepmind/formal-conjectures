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

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Chebyshev
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Operator-Gram and Hölder Estimates for Dirichlet Polynomials

This file establishes spectral-theorem-free operator-Gram and discrete Hölder inequalities used by
`FormalConjectures.Books.MontgomeryLargeValues` to formalize basic API and reductions around
Montgomery's Large Values Conjecture and the Guth–Maynard large-values theorem (Montgomery 1971,
1994; Guth and Maynard 2024, §4):

1. `hollow_gram_expand_complex`: splits the dyadic frequency square
   $\sum_{N < n \le 2N} \|\sum_{t \in W} f(t) n^{it}\|^2$ into its exact diagonal energy
   $N \sum_{t \in W} \|f(t)\|^2$ and hollow phase-difference Gram form.
2. `centered_cubic_gram_bound`: quadratic-form bound in a fixed vector inspired by Guth and
   Maynard (2024, §4), proving
   $\frac{|W|^3 V^6}{4 N^3} \le N \|h\|_2^2 +
   \sum_{t_1, t_2 \in W} \operatorname{Re}(\overline{h(t_1)} h(t_2) H(t_1, t_2))$
   for $h = H u$ whenever $2N^2 < |W| V^2$ and $\|u\|_2 = 1$; writing $A$ for the dyadic phase map,
   the right-hand side equals $\|A h\|_2^2 = \langle h, (N I + H) h \rangle$, whereas Guth–Maynard
   Lemma 4.2 bounds the largest singular value using a difference of traces.
3. `cubic_holder_three_two`: proves the discrete $(3, 3/2)$ Hölder inequality
   $(\sum_{i \in s} u_i w_i^2)^3 \le (\sum_{i \in s} u_i^3)(\sum_{i \in s} w_i^3)^2$ used to
   combine the fourth moment of $\zeta(1/2 + it)$ with the $L^2$ mean value of a Möbius mollifier.
-/

@[expose] public section

namespace DirichletPolynomialLargeValues

open Complex Finset
open scoped BigOperators

theorem star_nat_cpow_mul_nat_cpow (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * (n : ℂ) ^ ((t₂ : ℂ) * Complex.I) =
      (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
    Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  rw [← Complex.exp_add]
  congr 1
  push_cast
  ring

theorem star_nat_cpow_diff (n : ℕ) (t₁ t₂ : ℝ) (hn : 0 < n) :
    star ((n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) =
      (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
  have hnC : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC, ← Complex.natCast_log]
  rw [Complex.star_def, ← Complex.exp_conj]
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  congr 1
  push_cast
  ring

/-- Exact diagonal-plus-hollow Gram decomposition of a dyadic Dirichlet polynomial square sum. -/
theorem hollow_gram_expand_complex (N : ℕ) (W : Finset ℝ) (f : ℝ → ℂ) (hN : 0 < N) :
    (((∑ n ∈ Finset.Ioc N (2 * N),
        ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
      (((N : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (if t₁ = t₂ then 0 else
            ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
  let I : Finset ℕ := Finset.Ioc N (2 * N)
  have hICard : I.card = N := by
    dsimp [I]; rw [Nat.card_Ioc]; omega
  have hPoint : ∀ n ∈ I,
      ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) =
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
    intro n hn
    have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, ← Complex.star_def]
    rw [star_sum, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro t₁ _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro t₂ _
    rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₁ t₂ hnPos]
    ring
  calc
    (((∑ n ∈ I, ‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) : ℝ) : ℂ) =
        ∑ n ∈ I, ((‖∑ t ∈ W, f t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2 : ℝ) : ℂ) := by
      push_cast; rfl
    _ = ∑ n ∈ I, ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := Finset.sum_congr rfl hPoint
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ *
          ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₁ _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro t₂ _
      rw [← Finset.mul_sum]
    _ = ∑ t₁ ∈ W, ∑ t₂ ∈ W,
          ((if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
            star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I))) := by
      apply Finset.sum_congr rfl
      intro t₁ _
      apply Finset.sum_congr rfl
      intro t₂ _
      by_cases hEq : t₁ = t₂ <;> simp [hEq]
    _ = (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
            ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      simp only [Finset.sum_add_distrib]
    _ = (((N : ℝ) * ∑ t ∈ W, ‖f t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (f t₁) * f t₂ * (if t₁ = t₂ then 0 else
            ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)) := by
      congr 1
      have hDiag :
          (∑ t₁ ∈ W, ∑ t₂ ∈ W, if t₁ = t₂ then star (f t₁) * f t₂ *
              ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I) else 0) =
            ∑ t₁ ∈ W, ((‖f t₁‖ ^ 2 : ℝ) : ℂ) * (N : ℂ) := by
        apply Finset.sum_congr rfl
        intro t₁ ht₁
        rw [Finset.sum_ite_eq W t₁, if_pos ht₁]
        simp only [sub_self, Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        have hSumOne : (∑ _n ∈ I, (1 : ℂ)) = (N : ℂ) := by
          rw [Finset.sum_const, hICard, nsmul_eq_mul, mul_one]
        have hStarF : star (f t₁) * f t₁ = ((‖f t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        rw [hSumOne, hStarF]
      rw [hDiag, ← Finset.sum_mul]
      push_cast
      ring

/-- Quadratic-form bound in a fixed vector $h = H u$ inspired by Guth and Maynard
(`arXiv:2405.20552`, §4): writing $A$ for the dyadic phase map, the right-hand side is
$\|A h\|_2^2 = \langle h, (N I + H) h \rangle$, whereas Lemma 4.2 of Guth and Maynard bounds the
largest singular value using a difference of traces. -/
theorem centered_cubic_gram_bound (N : ℕ) (V : ℝ) (W : Finset ℝ) (u : ℝ → ℂ)
    (hN : 0 < N) (_hV : 0 < V) (hDiag : 2 * (N : ℝ) ^ (2 : ℕ) < (W.card : ℝ) * V ^ 2)
    (huNorm : ∑ t ∈ W, ‖u t‖ ^ 2 = 1)
    (huL2 : (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤
      ∑ n ∈ Finset.Ioc N (2 * N), ‖∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)‖ ^ 2) :
    let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
      ∑ n ∈ Finset.Ioc N (2 * N), (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
    let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
    (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) ≤
      (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
        ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re := by
  dsimp only
  let I : Finset ℕ := Finset.Ioc N (2 * N)
  have hICard : I.card = N := by dsimp [I]; rw [Nat.card_Ioc]; omega
  have hNR : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN
  let H : ℝ → ℝ → ℂ := fun t₁ t₂ => if t₁ = t₂ then 0 else
    ∑ n ∈ I, (n : ℂ) ^ (((t₂ - t₁ : ℝ) : ℂ) * Complex.I)
  let h : ℝ → ℂ := fun t₁ => ∑ t₂ ∈ W, H t₁ t₂ * u t₂
  let v : ℕ → ℂ := fun n => ∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)
  let w : ℕ → ℂ := fun n => ∑ t₁ ∈ W, h t₁ * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)
  let d : ℝ := ∑ n ∈ I, ‖v n‖ ^ 2
  have hdLower : (W.card : ℝ) * V ^ 2 / (N : ℝ) ≤ d := huL2
  have hdPos : 0 < d := by
    have h1 : 2 * (N : ℝ) < (W.card : ℝ) * V ^ 2 / (N : ℝ) := by
      rw [lt_div_iff₀ hNR]; linarith [hDiag]
    linarith
  have hdSubHalf : (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) ≤ d - (N : ℝ) := by
    have hHalf : (N : ℝ) < (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by
      rw [lt_div_iff₀ (by positivity)]; linarith [hDiag]
    have hSplit : (W.card : ℝ) * V ^ 2 / (N : ℝ) =
        (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) + (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by ring
    linarith [hdLower, hHalf, hSplit]
  have hdSubPos : 0 < d - (N : ℝ) := by
    have hHalfPos : 0 < (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by
      have h1 : 0 < 2 * (N : ℝ) ^ (2 : ℕ) := by positivity
      exact div_pos (lt_trans h1 hDiag) (by positivity)
    linarith
  have hExpandH := hollow_gram_expand_complex N W h hN
  have hFreqEq : (N : ℝ) * (∑ t₁ ∈ W, ‖h t₁‖ ^ 2) +
      ∑ t₁ ∈ W, ∑ t₂ ∈ W, (star (h t₁) * h t₂ * H t₁ t₂).re =
      ∑ n ∈ I, ‖w n‖ ^ 2 := by
    have hRe := congr_arg Complex.re hExpandH
    simp only [Complex.ofReal_re, Complex.add_re, Complex.re_sum] at hRe
    exact hRe.symm
  have hExpandU := hollow_gram_expand_complex N W u hN
  have hInnerUH : (∑ t₁ ∈ W, star (u t₁) * h t₁) = ((d - (N : ℝ) : ℝ) : ℂ) := by
    have hRewrite : (∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂) =
        ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      apply Finset.sum_congr rfl
      intro t₁ _
      dsimp [h]
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro t₂ _; ring
    have hU : (d : ℂ) = (((N : ℝ) * 1 : ℝ) : ℂ) + ∑ t₁ ∈ W, star (u t₁) * h t₁ := by
      have hTmp : (d : ℂ) = (((N : ℝ) * ∑ t ∈ W, ‖u t‖ ^ 2 : ℝ) : ℂ) +
          ∑ t₁ ∈ W, ∑ t₂ ∈ W, star (u t₁) * u t₂ * H t₁ t₂ := hExpandU
      rw [huNorm, hRewrite] at hTmp
      exact hTmp
    push_cast at hU ⊢
    linear_combination -hU
  have hHNormLower : (d - (N : ℝ)) ^ 2 ≤ ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
    have h1 : d - (N : ℝ) ≤ ∑ t₁ ∈ W, ‖u t₁‖ * ‖h t₁‖ := by
      calc
        d - (N : ℝ) = |d - (N : ℝ)| := (abs_of_pos hdSubPos).symm
        _ = ‖((d - (N : ℝ) : ℝ) : ℂ)‖ := (Complex.norm_real _).symm
        _ = ‖∑ t₁ ∈ W, star (u t₁) * h t₁‖ := by rw [hInnerUH]
        _ ≤ ∑ t₁ ∈ W, ‖star (u t₁) * h t₁‖ := norm_sum_le _ _
        _ = ∑ t₁ ∈ W, ‖u t₁‖ * ‖h t₁‖ := by
          apply Finset.sum_congr rfl; intro t₁ _; rw [norm_mul, norm_star]
    have hSq := pow_le_pow_left₀ hdSubPos.le h1 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq W (fun t => ‖u t‖) (fun t => ‖h t‖)
    rw [huNorm, one_mul] at hCS
    exact hSq.trans hCS
  have hInnerVW : (∑ n ∈ I, star (v n) * w n) =
      (((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
    have hStarKernel : ∀ t₁ ∈ W, ∀ t₂ ∈ W,
        (∑ n ∈ I, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I)) =
          (if t₁ = t₂ then (N : ℂ) else 0) + star (H t₁ t₂) := by
      intro t₁ _ t₂ _
      by_cases hEq : t₁ = t₂
      · subst hEq
        simp only [H, ↓reduceIte, star_zero, add_zero, sub_self,
          Complex.ofReal_zero, zero_mul, Complex.cpow_zero]
        rw [Finset.sum_const, hICard, nsmul_eq_mul, mul_one]
      · simp only [H, hEq, ↓reduceIte, zero_add, star_sum]
        apply Finset.sum_congr rfl
        intro n hn
        exact (star_nat_cpow_diff n t₁ t₂ (lt_trans hN (Finset.mem_Ioc.mp hn).1)).symm
    have hAdjV : ∀ t₁ ∈ W,
        (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
          (N : ℂ) * star (u t₁) + star (h t₁) := by
      intro t₁ ht₁
      calc
        (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) =
            ∑ n ∈ I, ∑ t₂ ∈ W, star (u t₂) *
              (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          apply Finset.sum_congr rfl
          intro n hn
          have hnPos : 0 < n := lt_trans hN (Finset.mem_Ioc.mp hn).1
          change star (∑ t ∈ W, u t * (n : ℂ) ^ ((t : ℂ) * Complex.I)) *
              (n : ℂ) ^ ((t₁ : ℂ) * Complex.I) =
            ∑ t₂ ∈ W, star (u t₂) * (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I)
          rw [star_sum, Finset.sum_mul]
          apply Finset.sum_congr rfl
          intro t₂ _
          rw [star_mul, ← star_nat_cpow_mul_nat_cpow n t₂ t₁ hnPos]; ring
        _ = ∑ t₂ ∈ W, star (u t₂) *
              ∑ n ∈ I, (n : ℂ) ^ (((t₁ - t₂ : ℝ) : ℂ) * Complex.I) := by
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl
          intro t₂ _; rw [← Finset.mul_sum]
        _ = ∑ t₂ ∈ W, ((if t₁ = t₂ then star (u t₂) * (N : ℂ) else 0) +
              star (H t₁ t₂ * u t₂)) := by
          apply Finset.sum_congr rfl
          intro t₂ ht₂
          rw [hStarKernel t₁ ht₁ t₂ ht₂, mul_add, star_mul]
          by_cases hEq : t₁ = t₂ <;> simp [hEq, mul_comm]
        _ = (N : ℂ) * star (u t₁) + star (h t₁) := by
          rw [Finset.sum_add_distrib, Finset.sum_ite_eq W t₁, if_pos ht₁]
          have hStarH : star (h t₁) = ∑ t₂ ∈ W, star (H t₁ t₂ * u t₂) := by
            change star (∑ t₂ ∈ W, H t₁ t₂ * u t₂) = _; exact star_sum _ _
          rw [hStarH, mul_comm]
    calc
      (∑ n ∈ I, star (v n) * w n) =
          ∑ t₁ ∈ W, (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
        calc
          (∑ n ∈ I, star (v n) * w n) =
              ∑ n ∈ I, ∑ t₁ ∈ W, (star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            apply Finset.sum_congr rfl
            intro n _; dsimp [w]; rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro t₁ _; ring
          _ = ∑ t₁ ∈ W, (∑ n ∈ I, star (v n) * (n : ℂ) ^ ((t₁ : ℂ) * Complex.I)) * h t₁ := by
            rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro t₁ _; rw [← Finset.sum_mul]
      _ = ∑ t₁ ∈ W, ((N : ℂ) * (star (u t₁) * h t₁) + ((‖h t₁‖ ^ 2 : ℝ) : ℂ)) := by
        apply Finset.sum_congr rfl
        intro t₁ ht₁
        rw [hAdjV t₁ ht₁]
        have hStarH : star (h t₁) * h t₁ = ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
          rw [Complex.star_def, ← Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_norm_sq]
        linear_combination hStarH
      _ = (N : ℂ) * (∑ t₁ ∈ W, star (u t₁) * h t₁) +
            ∑ t₁ ∈ W, ((‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = (((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [hInnerUH]; push_cast; ring
  have hWSqLower : d * (d - (N : ℝ)) ^ 2 ≤ ∑ n ∈ I, ‖w n‖ ^ 2 := by
    have hValPos : 0 < (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
      have h1 : 0 < (N : ℝ) * (d - (N : ℝ)) := mul_pos hNR hdSubPos
      have h2 : 0 ≤ ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := Finset.sum_nonneg (fun _ _ => sq_nonneg _)
      linarith
    have hStep : d * (d - (N : ℝ)) ≤ ∑ n ∈ I, ‖v n‖ * ‖w n‖ := by
      have hAlg : d * (d - (N : ℝ)) ≤ (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := by
        nlinarith [hHNormLower]
      calc
        d * (d - (N : ℝ)) ≤ (N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 := hAlg
        _ = |(N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2| := (abs_of_pos hValPos).symm
        _ = ‖(((N : ℝ) * (d - (N : ℝ)) + ∑ t₁ ∈ W, ‖h t₁‖ ^ 2 : ℝ) : ℂ)‖ :=
          (Complex.norm_real _).symm
        _ = ‖∑ n ∈ I, star (v n) * w n‖ := by rw [hInnerVW]
        _ ≤ ∑ n ∈ I, ‖star (v n) * w n‖ := norm_sum_le _ _
        _ = ∑ n ∈ I, ‖v n‖ * ‖w n‖ := by
          apply Finset.sum_congr rfl; intro n _; rw [norm_mul, norm_star]
    have hSq := pow_le_pow_left₀ (mul_nonneg hdPos.le hdSubPos.le) hStep 2
    have hCS := Finset.sum_mul_sq_le_sq_mul_sq I (fun n => ‖v n‖) (fun n => ‖w n‖)
    have hComb : d ^ 2 * (d - (N : ℝ)) ^ 2 ≤ d * ∑ n ∈ I, ‖w n‖ ^ 2 := by
      calc
        d ^ 2 * (d - (N : ℝ)) ^ 2 = (d * (d - (N : ℝ))) ^ 2 := by ring
        _ ≤ (∑ n ∈ I, ‖v n‖ * ‖w n‖) ^ 2 := hSq
        _ ≤ d * ∑ n ∈ I, ‖w n‖ ^ 2 := hCS
    nlinarith [hdPos, hComb]
  have hSubSq : ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 ≤ (d - (N : ℝ)) ^ 2 := by
    have hLNonneg : 0 ≤ (W.card : ℝ) * V ^ 2 / (2 * (N : ℝ)) := by positivity
    exact pow_le_pow_left₀ hLNonneg hdSubHalf 2
  have hProd : ((W.card : ℝ) * V ^ 2 / (N : ℝ)) *
      ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 ≤ d * (d - (N : ℝ)) ^ 2 :=
    mul_le_mul hdLower hSubSq (sq_nonneg _) hdPos.le
  have hEqLHS : (W.card : ℝ) ^ (3 : ℕ) * V ^ (6 : ℕ) / (4 * (N : ℝ) ^ (3 : ℕ)) =
      ((W.card : ℝ) * V ^ 2 / (N : ℝ)) *
        ((W.card : ℝ) * V ^ 2 / (2 * (N : ℝ))) ^ 2 := by
    field_simp [hNR.ne']; ring
  rw [hEqLHS, hFreqEq]
  exact hProd.trans hWSqLower

/-- Discrete $(3, 3/2)$ Hölder inequality
$(\sum_{i \in s} u_i w_i^2)^3 \le (\sum u_i^3)(\sum w_i^3)^2$
proved via the polynomial AM–GM identity $x^3 + 2 y^3 - 3 x y^2 = (x - y)^2 (x + 2 y) \ge 0$. -/
theorem cubic_holder_three_two {ι : Type*} (s : Finset ι) (u w : ι → ℝ)
    (hu : ∀ i ∈ s, 0 ≤ u i) (hw : ∀ i ∈ s, 0 ≤ w i) :
    (∑ i ∈ s, u i * (w i) ^ 2) ^ 3 ≤
      (∑ i ∈ s, (u i) ^ 3) * (∑ i ∈ s, (w i) ^ 3) ^ 2 := by
  let A : ℝ := ∑ i ∈ s, (u i) ^ 3
  let B : ℝ := ∑ i ∈ s, (w i) ^ 3
  have hA0 : 0 ≤ A := Finset.sum_nonneg fun i hi => pow_nonneg (hu i hi) 3
  have hB0 : 0 ≤ B := Finset.sum_nonneg fun i hi => pow_nonneg (hw i hi) 3
  rcases eq_or_lt_of_le hA0 with hAeq | hApos
  · have huZero : ∀ i ∈ s, u i = 0 := by
      intro i hi
      have hterm0 : (u i) ^ 3 = 0 :=
        le_antisymm
          ((Finset.single_le_sum (fun j hj => pow_nonneg (hu j hj) 3) hi).trans hAeq.symm.le)
          (pow_nonneg (hu i hi) 3)
      exact eq_zero_of_pow_eq_zero hterm0
    have hLHS : ∑ i ∈ s, u i * (w i) ^ 2 = 0 :=
      Finset.sum_eq_zero fun i hi => by rw [huZero i hi, zero_mul]
    rw [hLHS, zero_pow (by decide)]; exact mul_nonneg hA0 (sq_nonneg B)
  · rcases eq_or_lt_of_le hB0 with hBeq | hBpos
    · have hwZero : ∀ i ∈ s, w i = 0 := by
        intro i hi
        have hterm0 : (w i) ^ 3 = 0 :=
          le_antisymm
            ((Finset.single_le_sum (fun j hj => pow_nonneg (hw j hj) 3) hi).trans hBeq.symm.le)
            (pow_nonneg (hw i hi) 3)
        exact eq_zero_of_pow_eq_zero hterm0
      have hLHS : ∑ i ∈ s, u i * (w i) ^ 2 = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [hwZero i hi]; ring
      rw [hLHS, zero_pow (by decide)]; exact mul_nonneg hA0 (sq_nonneg B)
    · let α : ℝ := A ^ (1 / 3 : ℝ)
      let β : ℝ := B ^ (1 / 3 : ℝ)
      have hαPos : 0 < α := Real.rpow_pos_of_pos hApos _
      have hβPos : 0 < β := Real.rpow_pos_of_pos hBpos _
      have hα3 : α ^ (3 : ℕ) = A := by
        dsimp [α]; rw [← Real.rpow_natCast, ← Real.rpow_mul hApos.le]; norm_num
      have hβ3 : β ^ (3 : ℕ) = B := by
        dsimp [β]; rw [← Real.rpow_natCast, ← Real.rpow_mul hBpos.le]; norm_num
      have hPoint : ∀ i ∈ s,
          3 * (u i / α) * (w i / β) ^ 2 ≤ (u i / α) ^ 3 + 2 * (w i / β) ^ 3 := by
        intro i hi
        have hx : 0 ≤ u i / α := div_nonneg (hu i hi) hαPos.le
        have hy : 0 ≤ w i / β := div_nonneg (hw i hi) hβPos.le
        have hsq : 0 ≤ (u i / α - w i / β) ^ 2 * (u i / α + 2 * (w i / β)) :=
          mul_nonneg (sq_nonneg _) (by linarith)
        nlinarith
      have hSumNorm : 3 * ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 ≤ 3 := by
        calc
          3 * ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 =
              ∑ i ∈ s, 3 * (u i / α) * (w i / β) ^ 2 := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro _ _; ring
          _ ≤ ∑ i ∈ s, ((u i / α) ^ 3 + 2 * (w i / β) ^ 3) := Finset.sum_le_sum hPoint
          _ = (∑ i ∈ s, (u i) ^ 3) / α ^ 3 + 2 * ((∑ i ∈ s, (w i) ^ 3) / β ^ 3) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_div, Finset.sum_div]
            congr 1
            · apply Finset.sum_congr rfl; intro _ _; rw [div_pow]
            · congr 1; apply Finset.sum_congr rfl; intro _ _; rw [div_pow]
          _ = A / A + 2 * (B / B) := by rw [hα3, hβ3]
          _ = 3 := by field_simp [hApos.ne', hBpos.ne']; ring
      have hSumLe1 : ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 ≤ 1 := by linarith
      have hFactor :
          (∑ i ∈ s, u i * (w i) ^ 2) / (α * β ^ 2) =
            ∑ i ∈ s, (u i / α) * (w i / β) ^ 2 := by
        rw [Finset.sum_div]
        apply Finset.sum_congr rfl
        intro _ _; rw [div_pow]; field_simp [hαPos.ne', hβPos.ne']
      have hSumLe : ∑ i ∈ s, u i * (w i) ^ 2 ≤ α * β ^ 2 := by
        rw [← div_le_one (mul_pos hαPos (pow_pos hβPos 2)), hFactor]
        exact hSumLe1
      have hSumNonneg : 0 ≤ ∑ i ∈ s, u i * (w i) ^ 2 :=
        Finset.sum_nonneg fun i hi => mul_nonneg (hu i hi) (sq_nonneg _)
      calc
        (∑ i ∈ s, u i * (w i) ^ 2) ^ 3 ≤ (α * β ^ 2) ^ 3 :=
          pow_le_pow_left₀ hSumNonneg hSumLe 3
        _ = α ^ 3 * (β ^ 3) ^ 2 := by ring
        _ = A * B ^ 2 := by rw [hα3, hβ3]

end DirichletPolynomialLargeValues
