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

public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Trivial zeros of the Riemann zeta function

This file records that a zero of `riemannZeta` with $\operatorname{Re} s \le 0$ is a
trivial zero, using the functional equation and nonvanishing on $\operatorname{Re} s \ge 1$.
-/

@[expose] public section

open Complex

/-- A zero of `riemannZeta` with $\operatorname{Re} s \le 0$ is a trivial zero. -/
theorem riemannZeta_trivial_of_re_nonpos {s : ℂ} (hz : riemannZeta s = 0) (h0 : s.re ≤ 0) :
    ∃ n : ℕ, s = -2 * (n + 1) := by
  have hs0 : s ≠ 0 := by
    rintro rfl
    norm_num [riemannZeta_zero] at hz
  have hwre : 1 ≤ (1 - s).re := by simp; linarith
  have hw1 : 1 - s ≠ 1 := by
    intro h; apply hs0; linear_combination -h
  have hwn (n : ℕ) : 1 - s ≠ -n := by
    intro h
    have := congrArg Complex.re h
    simp at this
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hfe := riemannZeta_one_sub hwn hw1
  rw [sub_sub_cancel, hz] at hfe
  have hP : (2 * (Real.pi : ℂ)) ^ (-(1 - s)) ≠ 0 := by
    rw [Ne, Complex.cpow_eq_zero_iff, not_and_or]
    exact .inl (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
  have hcos : Complex.cos (Real.pi * (1 - s) / 2) = 0 := by
    have := hfe.symm
    simp only [mul_eq_zero, OfNat.ofNat_ne_zero, false_or, hP,
      Complex.Gamma_ne_zero hwn, riemannZeta_ne_zero_of_one_le_re hwre, or_false] at this
    exact this
  obtain ⟨k, hk⟩ := Complex.cos_eq_zero_iff.mp hcos
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hwk : 1 - s = 2 * k + 1 := by
    have h2 : (Real.pi : ℂ) * ((1 - s) - (2 * k + 1)) = 0 := by linear_combination 2 * hk
    rcases mul_eq_zero.mp h2 with h | h
    · exact absurd h hpi
    · linear_combination h
  have hk1 : 1 ≤ k := by
    have hre := congrArg Complex.re hwk
    simp at hre
    have hk0 : k ≠ 0 := by
      rintro rfl; apply hw1; rw [hwk]; simp
    have : (0 : ℝ) ≤ k := by linarith
    have : (0 : ℤ) ≤ k := by exact_mod_cast this
    omega
  refine ⟨(k - 1).toNat, ?_⟩
  have hkn : (((k - 1).toNat : ℕ) : ℂ) = (k : ℂ) - 1 := by
    have : (((k - 1).toNat : ℕ) : ℤ) = k - 1 := Int.toNat_of_nonneg (by omega)
    exact_mod_cast this
  rw [hkn]
  linear_combination -hwk
