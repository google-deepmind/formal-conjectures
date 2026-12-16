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

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.NumberTheory.AbelSummation
public import Mathlib.NumberTheory.Chebyshev

@[expose] public section

/-!
# A bound for the first moment of `log p / p` over a window

For primes in a window `(x, y]` with `0 < x ≤ y` we have

$$\sum_{x < p \le y} \frac{\log p}{p} \le \log 4 \cdot \left(\log \frac{y}{x} + 1\right).$$

This is the standard partial-summation estimate used whenever a weighted prime sum has to be
compared against a Chebyshev-type pointwise bound: the factor `log (y / x)` is what makes the
estimate small on short windows, and no prime-distribution input beyond `θ x ≤ log 4 * x` is
needed. The proof applies Abel summation to `primeLogCoeff` with `t ↦ t⁻¹`, then bounds the
three resulting terms separately.

The statement holds unconditionally — this is not a fragment of any conjecture, it is an
elementary lemma about `Chebyshev.theta`.
-/

open Finset MeasureTheory Real intervalIntegral
open scoped Interval

/-- The "prime log" coefficient: `log n` when `n` is prime and `0` otherwise.

This is `Chebyshev.theta` written as a sum over all naturals rather than a filtered sum,
which is the shape Abel summation expects. -/
noncomputable def primeLogCoeff (n : ℕ) : ℝ := if n.Prime then Real.log n else 0

theorem theta_eq_sum_primeLogCoeff (t : ℝ) :
    Chebyshev.theta t = ∑ n ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff n := by
  rw [Chebyshev.theta_eq_sum_Icc, Finset.sum_filter]
  simp [primeLogCoeff]

/-- The window bound: `∑_{x < p ≤ y} log p / p ≤ log 4 * (log (y / x) + 1)`. -/
theorem sum_log_div_le_window {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) :
    ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, Real.log p / p
      ≤ Real.log 4 * (Real.log (y / x) + 1) := by
  have hy : 0 < y := lt_of_lt_of_le hx hxy
  -- Step 1: put the sum in the shape required by Abel summation.
  have hL : ∑ p ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊ with p.Prime, Real.log p / p
      = ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (k : ℝ)⁻¹ * primeLogCoeff k := by
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hk
    · simp only [primeLogCoeff, if_pos hk]
      rw [div_eq_mul_inv, mul_comm]
    · simp [primeLogCoeff, if_neg hk]
  -- Step 2: Abel summation.
  have hdiff : ∀ t ∈ Set.Icc x y, DifferentiableAt ℝ (fun t : ℝ => t⁻¹) t := by
    intro t ht
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
    exact differentiableAt_inv_iff.mpr ht0
  have hint : IntegrableOn (deriv (fun t : ℝ => t⁻¹)) (Set.Icc x y) := by
    have hd : deriv (fun t : ℝ => t⁻¹) = fun t : ℝ => -(t ^ 2)⁻¹ :=
      funext fun t => deriv_inv
    rw [hd]
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
    have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hAbel :=
    sum_mul_eq_sub_sub_integral_mul (c := primeLogCoeff) (f := fun t : ℝ => t⁻¹)
      (a := x) (b := y) hx.le hxy hdiff hint
  -- Step 3: rewrite the parts in terms of `θ`.
  have hmain : ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (k : ℝ)⁻¹ * primeLogCoeff k
      = y⁻¹ * Chebyshev.theta y - x⁻¹ * Chebyshev.theta x
        + ∫ t in Set.Ioc x y, (t ^ 2)⁻¹ * Chebyshev.theta t := by
    rw [hAbel]
    rw [← theta_eq_sum_primeLogCoeff y, ← theta_eq_sum_primeLogCoeff x]
    have hcongr : ∫ t in Set.Ioc x y,
          deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff k
        = ∫ t in Set.Ioc x y, -((t ^ 2)⁻¹ * Chebyshev.theta t) := by
      have hfun :
          (fun t : ℝ =>
            deriv (fun t : ℝ => t⁻¹) t * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff k)
            = fun t : ℝ => -((t ^ 2)⁻¹ * Chebyshev.theta t) := by
        funext u
        rw [deriv_inv, ← theta_eq_sum_primeLogCoeff]
        ring
      rw [hfun]
    rw [hcongr]
    rw [MeasureTheory.integral_neg (fun t : ℝ => (t ^ 2)⁻¹ * Chebyshev.theta t)]
    ring
  -- Step 4: bound each of the three pieces.
  have h1 : y⁻¹ * Chebyshev.theta y ≤ Real.log 4 := by
    have h := Chebyshev.theta_le_log4_mul_x hy.le
    rw [inv_mul_eq_div]
    exact (div_le_iff₀ hy).mpr h
  have h2 : -(x⁻¹ * Chebyshev.theta x) ≤ 0 := by
    have hnn : 0 ≤ x⁻¹ * Chebyshev.theta x :=
      mul_nonneg (inv_nonneg.mpr hx.le) (Chebyshev.theta_nonneg x)
    linarith
  have hIntF : IntervalIntegrable (fun t : ℝ => (t ^ 2)⁻¹ * Chebyshev.theta t) volume x y := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr ?_
    have h0 : IntegrableOn
        (fun t : ℝ => (t ^ 2)⁻¹ * ∑ k ∈ Finset.Icc 0 ⌊t⌋₊, primeLogCoeff k) (Set.Icc x y) :=
      integrableOn_mul_sum_Icc primeLogCoeff hx.le (g := fun t : ℝ => (t ^ 2)⁻¹) ?_
    · simpa [theta_eq_sum_primeLogCoeff] using h0
    · refine ContinuousOn.integrableOn_Icc fun t ht => ?_
      have ht0 : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
      have h2 : t ^ 2 ≠ 0 := pow_ne_zero 2 ht0
      exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hIntG : IntervalIntegrable (fun t : ℝ => Real.log 4 * t⁻¹) volume x y := by
    refine (intervalIntegrable_iff_integrableOn_Icc_of_le hxy).mpr ?_
    refine ContinuousOn.integrableOn_Icc fun t ht => ?_
    have ht0 : t ≠ 0 := (lt_of_lt_of_le hx ht.1).ne'
    exact ContinuousAt.continuousWithinAt (by fun_prop (disch := assumption))
  have hmono : ∫ t in x..y, (t ^ 2)⁻¹ * Chebyshev.theta t
      ≤ ∫ t in x..y, Real.log 4 * t⁻¹ := by
    refine integral_mono_on hxy hIntF hIntG fun t ht => ?_
    have ht0 : 0 < t := lt_of_lt_of_le hx ht.1
    have hpos : (0 : ℝ) < (t ^ 2)⁻¹ := inv_pos.mpr (pow_pos ht0 2)
    have hθ : Chebyshev.theta t ≤ Real.log 4 * t := Chebyshev.theta_le_log4_mul_x ht0.le
    calc (t ^ 2)⁻¹ * Chebyshev.theta t
        ≤ (t ^ 2)⁻¹ * (Real.log 4 * t) := mul_le_mul_of_nonneg_left hθ (le_of_lt hpos)
      _ = Real.log 4 * t⁻¹ := by
        have htne : t ≠ 0 := ht0.ne'
        field_simp
  have hval : ∫ t in x..y, Real.log 4 * t⁻¹ = Real.log 4 * Real.log (y / x) := by
    rw [intervalIntegral.integral_const_mul, integral_inv_of_pos hx hy]
  have h3 : ∫ t in x..y, (t ^ 2)⁻¹ * Chebyshev.theta t
      ≤ Real.log 4 * Real.log (y / x) := by
    calc ∫ t in x..y, (t ^ 2)⁻¹ * Chebyshev.theta t
        ≤ ∫ t in x..y, Real.log 4 * t⁻¹ := hmono
      _ = Real.log 4 * Real.log (y / x) := hval
  -- Step 5: assemble.
  rw [hL]
  calc ∑ k ∈ Finset.Ioc ⌊x⌋₊ ⌊y⌋₊, (k : ℝ)⁻¹ * primeLogCoeff k
      = y⁻¹ * Chebyshev.theta y - x⁻¹ * Chebyshev.theta x
          + ∫ t in Set.Ioc x y, (t ^ 2)⁻¹ * Chebyshev.theta t := hmain
    _ = y⁻¹ * Chebyshev.theta y - x⁻¹ * Chebyshev.theta x
          + ∫ t in x..y, (t ^ 2)⁻¹ * Chebyshev.theta t := by
        rw [← intervalIntegral.integral_of_le hxy]
    _ ≤ Real.log 4 + ∫ t in x..y, (t ^ 2)⁻¹ * Chebyshev.theta t := by
        linarith [h1, h2]
    _ ≤ Real.log 4 + Real.log 4 * Real.log (y / x) := by
        linarith [h3]
    _ = Real.log 4 * (Real.log (y / x) + 1) := by ring
