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

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import FormalConjecturesForMathlib.NumberTheory.Bala79727.BinomModP3

@[expose] public section

open scoped BigOperators
open Polynomial

namespace Bala79727

/-! ### Part 1: Euler differential operator $\theta = X \frac{d}{dX}$ on `(ZMod p)[X]` -/

noncomputable def theta {R : Type*} [CommSemiring R] (P : Polynomial R) : Polynomial R :=
  X * P.derivative

lemma coeff_theta {R : Type*} [CommSemiring R] (P : Polynomial R) (k : ℕ) :
    (theta P).coeff k = (k : R) * P.coeff k := by
  unfold theta
  cases k with
  | zero => simp
  | succ k =>
    rw [coeff_X_mul, coeff_derivative]
    push_cast; ring

lemma theta_add {R : Type*} [CommSemiring R] (P Q : Polynomial R) :
    theta (P + Q) = theta P + theta Q := by
  unfold theta; rw [derivative_add, mul_add]

lemma theta_sub {R : Type*} [CommRing R] (P Q : Polynomial R) :
    theta (P - Q) = theta P - theta Q := by
  unfold theta; rw [derivative_sub, mul_sub]

lemma theta_neg {R : Type*} [CommRing R] (P : Polynomial R) :
    theta (-P) = -theta P := by
  unfold theta; rw [derivative_neg, mul_neg]

lemma theta_mul {R : Type*} [CommSemiring R] (P Q : Polynomial R) :
    theta (P * Q) = theta P * Q + P * theta Q := by
  unfold theta; rw [derivative_mul]; ring

lemma theta_C_mul {R : Type*} [CommSemiring R] (c : R) (P : Polynomial R) :
    theta (C c * P) = C c * theta P := by
  unfold theta; rw [derivative_C_mul]; ring

lemma theta_C {R : Type*} [CommSemiring R] (c : R) :
    theta (C c) = 0 := by
  unfold theta; simp

lemma theta_one {R : Type*} [CommSemiring R] :
    theta (1 : Polynomial R) = 0 := by
  unfold theta; simp

lemma theta_two {R : Type*} [CommSemiring R] :
    theta (2 : Polynomial R) = 0 := by
  unfold theta; simp

lemma theta_X {R : Type*} [CommSemiring R] :
    theta (X : Polynomial R) = X := by
  unfold theta; simp

lemma theta_pow {R : Type*} [CommSemiring R] (P : Polynomial R) (n : ℕ) :
    theta (P ^ n) = C (n : R) * P ^ (n - 1) * theta P := by
  unfold theta; rw [derivative_pow]; simp; ring

lemma coeff_X_mul_theta_shift {R : Type*} [CommRing R] (a : R) (P : Polynomial R) (k : ℕ) :
    (X * (theta P + C a * P)).coeff (k + 1) = ((k : R) + a) * P.coeff k := by
  rw [coeff_X_mul, coeff_add, coeff_theta, coeff_C_mul]; ring

lemma natDegree_theta_le {R : Type*} [CommSemiring R] (P : Polynomial R) :
    (theta P).natDegree ≤ P.natDegree := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_theta, coeff_eq_zero_of_natDegree_lt hk, mul_zero]

/-! ### Part 2: The three polynomials $G_0, G_1, G_2 \in \mathbb{F}_p[X]$ and their 3rd-order ODEs -/

def g0Coeff (p r : ℕ) : ZMod p :=
  ((Nat.choose (2 * r) r : ZMod p) ^ 3)

def g1Coeff (p r : ℕ) : ZMod p :=
  g0Coeff p r * (6 * (harm1 p (2 * r) - harm1 p r))

def g2Coeff (p r : ℕ) : ZMod p :=
  g0Coeff p r * (18 * (harm1 p (2 * r) - harm1 p r) ^ 2 + 3 * (harm2 p r - 2 * harm2 p (2 * r)))

noncomputable def polyG0 (p : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1), C (g0Coeff p r) * X ^ r

noncomputable def polyG1 (p : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1), C (g1Coeff p r) * X ^ r

noncomputable def polyG2 (p : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1), C (g2Coeff p r) * X ^ r

lemma coeff_poly_range {R : Type*} [CommSemiring R] (n : ℕ) (f : ℕ → R) (k : ℕ) :
    (∑ r ∈ Finset.range (n + 1), C (f r) * X ^ r).coeff k = if k ≤ n then f k else 0 := by
  rw [finsetSum_coeff]
  simp only [coeff_C_mul, coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hk : k ≤ n
  · rw [if_pos hk, Finset.sum_eq_single k]
    · simp
    · intro b _ hbk; rw [if_neg (Ne.symm hbk)]
    · intro hk'; exact absurd (Finset.mem_range.mpr (by omega)) hk'
  · rw [if_neg hk]
    refine Finset.sum_eq_zero fun b hb => ?_
    rw [Finset.mem_range] at hb
    rw [if_neg (by omega)]

lemma coeff_polyG0 (p k : ℕ) :
    (polyG0 p).coeff k = if k ≤ (p - 1) / 2 then g0Coeff p k else 0 :=
  coeff_poly_range _ _ k

lemma coeff_polyG1 (p k : ℕ) :
    (polyG1 p).coeff k = if k ≤ (p - 1) / 2 then g1Coeff p k else 0 :=
  coeff_poly_range _ _ k

lemma coeff_polyG2 (p k : ℕ) :
    (polyG2 p).coeff k = if k ≤ (p - 1) / 2 then g2Coeff p k else 0 :=
  coeff_poly_range _ _ k

lemma natDegree_polyG0_le (p : ℕ) : (polyG0 p).natDegree ≤ (p - 1) / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyG0, if_neg (by omega)]

lemma natDegree_polyG1_le (p : ℕ) : (polyG1 p).natDegree ≤ (p - 1) / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyG1, if_neg (by omega)]

lemma natDegree_polyG2_le (p : ℕ) : (polyG2 p).natDegree ≤ (p - 1) / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyG2, if_neg (by omega)]

lemma eval_one_polyG0 (p : ℕ) : (polyG0 p).eval 1 = (halfS0 p : ZMod p) := by
  unfold polyG0 halfS0 g0Coeff
  simp [eval_finsetSum]

lemma eval_one_theta_polyG0 (p : ℕ) : (theta (polyG0 p)).eval 1 = halfS1 p := by
  have h : theta (polyG0 p) =
      ∑ r ∈ Finset.range ((p - 1) / 2 + 1), C ((r : ZMod p) * g0Coeff p r) * X ^ r := by
    ext k
    rw [coeff_theta, coeff_polyG0, coeff_poly_range]
    split_ifs <;> ring
  rw [h]; unfold halfS1 g0Coeff
  simp [eval_finsetSum]

lemma eval_one_theta2_polyG0 (p : ℕ) : (theta (theta (polyG0 p))).eval 1 = halfS2 p := by
  have h : theta (theta (polyG0 p)) =
      ∑ r ∈ Finset.range ((p - 1) / 2 + 1), C ((r : ZMod p) ^ 2 * g0Coeff p r) * X ^ r := by
    ext k
    rw [coeff_theta, coeff_theta, coeff_polyG0, coeff_poly_range]
    split_ifs <;> ring
  rw [h]; unfold halfS2 g0Coeff
  simp [eval_finsetSum]

lemma eval_one_polyG1 (p : ℕ) : (polyG1 p).eval 1 = 6 * halfT1 p := by
  unfold polyG1 halfT1 g1Coeff g0Coeff
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring

lemma eval_one_polyG2 (p : ℕ) : (polyG2 p).eval 1 = halfCr p := by
  unfold polyG2 halfCr g2Coeff g0Coeff
  simp [eval_finsetSum]

/-- One-step central binomial recurrence: $(r + 1) \binom{2(r+1)}{r+1} = 2 (2r + 1) \binom{2r}{r}$. -/
lemma centralBinom_succ_nat (r : ℕ) :
    (r + 1) * Nat.choose (2 * (r + 1)) (r + 1) = 2 * (2 * r + 1) * Nat.choose (2 * r) r := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (show r + 1 ≤ 2 * (r + 1) by omega)
  have h2 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
  rw [show 2 * (r + 1) - (r + 1) = r + 1 by omega] at h1
  rw [show 2 * r - r = r by omega] at h2
  have hpos : 0 < r.factorial * r.factorial := mul_pos (Nat.factorial_pos r) (Nat.factorial_pos r)
  apply Nat.eq_of_mul_eq_mul_right hpos
  have hfac1 : (r + 1).factorial = (r + 1) * r.factorial := Nat.factorial_succ r
  have hfac2 : (2 * (r + 1)).factorial = (2 * r + 2) * ((2 * r + 1) * (2 * r).factorial) := by
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
  -- multiply by (r + 1) as well!
  have hpos2 : 0 < r + 1 := Nat.succ_pos r
  apply Nat.eq_of_mul_eq_mul_left hpos2
  calc (r + 1) * ((r + 1) * Nat.choose (2 * (r + 1)) (r + 1) * (r.factorial * r.factorial))
      = Nat.choose (2 * (r + 1)) (r + 1) * ((r + 1) * r.factorial) * ((r + 1) * r.factorial) := by ring
    _ = (2 * (r + 1)).factorial := by rw [← hfac1]; simpa [mul_assoc] using h1
    _ = (2 * r + 2) * ((2 * r + 1) * (Nat.choose (2 * r) r * r.factorial * r.factorial)) := by
          rw [hfac2, h2]
    _ = (r + 1) * (2 * (2 * r + 1) * Nat.choose (2 * r) r * (r.factorial * r.factorial)) := by ring

lemma zmod_ne_zero_of_pos_lt {p n : ℕ} [Fact p.Prime] (h1 : 0 < n) (h2 : n < p) :
    (n : ZMod p) ≠ 0 := by
  intro h0
  have hdvd := (ZMod.natCast_eq_zero_iff n p).mp h0
  have := Nat.le_of_dvd h1 hdvd; omega

lemma two_ne_zero_zmod {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : (2 : ZMod p) ≠ 0 := by
  simpa using zmod_ne_zero_of_pos_lt (p := p) (n := 2) (by omega) (by omega)

lemma g0Coeff_succ {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (r : ℕ) :
    ((r + 1 : ℕ) : ZMod p) ^ 3 * g0Coeff p (r + 1) =
      64 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * g0Coeff p r := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have h := congrArg (fun n : ℕ => (n : ZMod p)) (centralBinom_succ_nat r)
  push_cast at h
  have h1 : ((r + 1 : ℕ) : ZMod p) * (Nat.choose (2 * (r + 1)) (r + 1) : ZMod p) =
      4 * ((r : ZMod p) + (2 : ZMod p)⁻¹) * (Nat.choose (2 * r) r : ZMod p) := by
    push_cast at h ⊢
    linear_combination h - 2 * (Nat.choose (2 * r) r : ZMod p) * h2inv
  unfold g0Coeff
  calc ((r + 1 : ℕ) : ZMod p) ^ 3 * (Nat.choose (2 * (r + 1)) (r + 1) : ZMod p) ^ 3
      = (((r + 1 : ℕ) : ZMod p) * (Nat.choose (2 * (r + 1)) (r + 1) : ZMod p)) ^ 3 := by ring
    _ = (4 * ((r : ZMod p) + (2 : ZMod p)⁻¹) * (Nat.choose (2 * r) r : ZMod p)) ^ 3 := by rw [h1]
    _ = 64 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * (Nat.choose (2 * r) r : ZMod p) ^ 3 := by ring

lemma harm1_diff_succ {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {r : ℕ} (_hr : r < (p - 1) / 2) :
    6 * (harm1 p (2 * (r + 1)) - harm1 p (r + 1)) - 6 * (harm1 p (2 * r) - harm1 p r) =
      3 * ((r : ZMod p) + (2 : ZMod p)⁻¹)⁻¹ - 3 * ((r : ZMod p) + 1)⁻¹ := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have hstep1 : harm1 p (r + 1) = harm1 p r + ((r + 1 : ℕ) : ZMod p)⁻¹ := by
    unfold harm1; rw [Finset.sum_Icc_succ_top (by omega)]
  have hstep2 : harm1 p (2 * (r + 1)) =
      harm1 p (2 * r) + ((2 * r + 1 : ℕ) : ZMod p)⁻¹ + ((2 * r + 2 : ℕ) : ZMod p)⁻¹ := by
    unfold harm1
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  rw [hstep1, hstep2]
  have h2r1 : ((2 * r + 1 : ℕ) : ZMod p) = 2 * ((r : ZMod p) + (2 : ZMod p)⁻¹) := by
    push_cast; linear_combination -h2inv
  have h2r2 : ((2 * r + 2 : ℕ) : ZMod p) = 2 * ((r : ZMod p) + 1) := by push_cast; ring
  have hr1 : ((r + 1 : ℕ) : ZMod p) = (r : ZMod p) + 1 := by push_cast; ring
  rw [h2r1, h2r2, hr1, mul_inv, mul_inv]
  field_simp [h2ne]
  ring

lemma harm2_diff_succ {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {r : ℕ} (_hr : r < (p - 1) / 2) :
    3 * (harm2 p (r + 1) - 2 * harm2 p (2 * (r + 1))) - 3 * (harm2 p r - 2 * harm2 p (2 * r)) =
      3 * (2 : ZMod p)⁻¹ * (((r : ZMod p) + 1)⁻¹ ^ 2 - ((r : ZMod p) + (2 : ZMod p)⁻¹)⁻¹ ^ 2) := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have hstep1 : harm2 p (r + 1) = harm2 p r + ((r + 1 : ℕ) : ZMod p)⁻¹ ^ 2 := by
    unfold harm2; rw [Finset.sum_Icc_succ_top (by omega)]
  have hstep2 : harm2 p (2 * (r + 1)) =
      harm2 p (2 * r) + ((2 * r + 1 : ℕ) : ZMod p)⁻¹ ^ 2 + ((2 * r + 2 : ℕ) : ZMod p)⁻¹ ^ 2 := by
    unfold harm2
    rw [show 2 * (r + 1) = (2 * r + 1) + 1 by omega,
      Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
  rw [hstep1, hstep2]
  have h2r1 : ((2 * r + 1 : ℕ) : ZMod p) = 2 * ((r : ZMod p) + (2 : ZMod p)⁻¹) := by
    push_cast; linear_combination -h2inv
  have h2r2 : ((2 * r + 2 : ℕ) : ZMod p) = 2 * ((r : ZMod p) + 1) := by push_cast; ring
  have hr1 : ((r + 1 : ℕ) : ZMod p) = (r : ZMod p) + 1 := by push_cast; ring
  rw [h2r1, h2r2, hr1, mul_inv, mul_inv, mul_pow, mul_pow]
  field_simp [h2ne]
  ring

lemma g1Coeff_succ {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {r : ℕ} (hr : r < (p - 1) / 2) :
    ((r : ZMod p) + 1) ^ 3 * g1Coeff p (r + 1) + 3 * ((r : ZMod p) + 1) ^ 2 * g0Coeff p (r + 1) =
      64 * (((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * g1Coeff p r +
        3 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 * g0Coeff p r) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have ha_ne : (r : ZMod p) + (2 : ZMod p)⁻¹ ≠ 0 := by
    intro h0
    have h2 : ((2 * r + 1 : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination 2 * h0 - h2inv
    exact zmod_ne_zero_of_pos_lt (by omega) (by omega) h2
  have hb_ne : (r : ZMod p) + 1 ≠ 0 := by
    have : ((r + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_pos_lt (by omega) (by omega)
    simpa using this
  have ha_inv : ((r : ZMod p) + (2 : ZMod p)⁻¹) * ((r : ZMod p) + (2 : ZMod p)⁻¹)⁻¹ = 1 :=
    mul_inv_cancel₀ ha_ne
  have hb_inv : ((r : ZMod p) + 1) * ((r : ZMod p) + 1)⁻¹ = 1 := mul_inv_cancel₀ hb_ne
  have hg0 : ((r : ZMod p) + 1) ^ 3 * g0Coeff p (r + 1) =
      64 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * g0Coeff p r := by
    simpa using g0Coeff_succ hp5 r
  have hd := harm1_diff_succ hp5 hr
  set d0 := 6 * (harm1 p (2 * r) - harm1 p r)
  set d1 := 6 * (harm1 p (2 * (r + 1)) - harm1 p (r + 1))
  have hd1 : d1 = d0 + 3 * ((r : ZMod p) + (2 : ZMod p)⁻¹)⁻¹ - 3 * ((r : ZMod p) + 1)⁻¹ := by
    linear_combination hd
  unfold g1Coeff
  change ((r : ZMod p) + 1) ^ 3 * (g0Coeff p (r + 1) * d1) +
      3 * ((r : ZMod p) + 1) ^ 2 * g0Coeff p (r + 1) =
    64 * (((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * (g0Coeff p r * d0) +
      3 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 * g0Coeff p r)
  rw [hd1]
  linear_combination
    (d0 + 3 * ((r : ZMod p) + (2 : ZMod p)⁻¹)⁻¹) * hg0 -
    3 * ((r : ZMod p) + 1) ^ 2 * g0Coeff p (r + 1) * hb_inv +
    192 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 * g0Coeff p r * ha_inv

lemma g2Coeff_succ {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) {r : ℕ} (hr : r < (p - 1) / 2) :
    ((r : ZMod p) + 1) ^ 3 * g2Coeff p (r + 1) +
      3 * ((r : ZMod p) + 1) ^ 2 * g1Coeff p (r + 1) +
      3 * ((r : ZMod p) + 1) * g0Coeff p (r + 1) =
    64 * (((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * g2Coeff p r +
      3 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 2 * g1Coeff p r +
      3 * ((r : ZMod p) + (2 : ZMod p)⁻¹) * g0Coeff p r) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have ha_ne : (r : ZMod p) + (2 : ZMod p)⁻¹ ≠ 0 := by
    intro h0
    have h2 : ((2 * r + 1 : ℕ) : ZMod p) = 0 := by
      push_cast; linear_combination 2 * h0 - h2inv
    exact zmod_ne_zero_of_pos_lt (by omega) (by omega) h2
  have hb_ne : (r : ZMod p) + 1 ≠ 0 := by
    have : ((r + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_pos_lt (by omega) (by omega)
    simpa using this
  have ha_inv : ((r : ZMod p) + (2 : ZMod p)⁻¹) * ((r : ZMod p) + (2 : ZMod p)⁻¹)⁻¹ = 1 :=
    mul_inv_cancel₀ ha_ne
  have hb_inv : ((r : ZMod p) + 1) * ((r : ZMod p) + 1)⁻¹ = 1 := mul_inv_cancel₀ hb_ne
  have hg0 : ((r : ZMod p) + 1) ^ 3 * g0Coeff p (r + 1) =
      64 * ((r : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * g0Coeff p r := by
    simpa using g0Coeff_succ hp5 r
  set a := (r : ZMod p) + (2 : ZMod p)⁻¹
  set b := (r : ZMod p) + 1
  set H10 := harm1 p (2 * r) - harm1 p r
  set H11 := harm1 p (2 * (r + 1)) - harm1 p (r + 1)
  set H20 := harm2 p r - 2 * harm2 p (2 * r)
  set H21 := harm2 p (r + 1) - 2 * harm2 p (2 * (r + 1))
  have hH1 : 6 * H11 = 6 * H10 + 3 * a⁻¹ - 3 * b⁻¹ := by
    linear_combination harm1_diff_succ hp5 hr
  have hH2 : 3 * H21 = 3 * H20 + 3 * (2 : ZMod p)⁻¹ * (b⁻¹ ^ 2 - a⁻¹ ^ 2) := by
    linear_combination harm2_diff_succ hp5 hr
  set D0 := 6 * H10
  set D1 := 6 * H11
  set E0 := 3 * H20
  set E1 := 3 * H21
  have h18_0 : 18 * H10 ^ 2 = (2 : ZMod p)⁻¹ * D0 ^ 2 := by
    simp only [D0]; linear_combination -18 * H10 ^ 2 * h2inv
  have h18_1 : 18 * H11 ^ 2 = (2 : ZMod p)⁻¹ * D1 ^ 2 := by
    simp only [D1]; linear_combination -18 * H11 ^ 2 * h2inv
  have hg2_0 : g2Coeff p r = g0Coeff p r * ((2 : ZMod p)⁻¹ * D0 ^ 2 + E0) := by
    unfold g2Coeff; rw [← h18_0]
  have hg2_1 : g2Coeff p (r + 1) = g0Coeff p (r + 1) * ((2 : ZMod p)⁻¹ * D1 ^ 2 + E1) := by
    unfold g2Coeff; rw [← h18_1]
  have hg1_0 : g1Coeff p r = g0Coeff p r * D0 := rfl
  have hg1_1 : g1Coeff p (r + 1) = g0Coeff p (r + 1) * D1 := rfl
  rw [hg2_0, hg2_1, hg1_0, hg1_1]
  have hD1 : D1 = D0 + 3 * a⁻¹ - 3 * b⁻¹ := hH1
  have hE1 : E1 = E0 + 3 * (2 : ZMod p)⁻¹ * (b⁻¹ ^ 2 - a⁻¹ ^ 2) := hH2
  rw [hD1, hE1]
  have hL : b ^ 3 * (g0Coeff p (r + 1) * ((2 : ZMod p)⁻¹ * (D0 + 3 * a⁻¹ - 3 * b⁻¹) ^ 2 +
        (E0 + 3 * (2 : ZMod p)⁻¹ * (b⁻¹ ^ 2 - a⁻¹ ^ 2)))) +
      3 * b ^ 2 * (g0Coeff p (r + 1) * (D0 + 3 * a⁻¹ - 3 * b⁻¹)) +
      3 * b * g0Coeff p (r + 1) =
      (b ^ 3 * g0Coeff p (r + 1)) * ((2 : ZMod p)⁻¹ * D0 ^ 2 + E0 + 3 * a⁻¹ * D0 + 3 * a⁻¹ ^ 2) := by
    have h2 : (2 : ZMod p) ≠ 0 := h2ne
    field_simp [h2, ha_ne, hb_ne]
    ring
  rw [hL, hg0]
  field_simp [h2ne, ha_ne]

/-! ### Part 3: Exact 3rd-order Picard-Fuchs ODEs for $(G_0, G_1, G_2)$ -/

noncomputable def pfL0 (p : ℕ) (P : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  let t1 := theta P
  let t2 := theta t1
  let t3 := theta t2
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  let sh3 := t3 + C (3 * inv2) * t2 + C (3 * inv2 ^ 2) * t1 + C (inv2 ^ 3) * P
  t3 - C 64 * X * sh3

noncomputable def pfL1 (p : ℕ) (P : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  let t1 := theta P
  let t2 := theta t1
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  let sh2 := C 3 * t2 + C (6 * inv2) * t1 + C (3 * inv2 ^ 2) * P
  C 3 * t2 - C 64 * X * sh2

noncomputable def pfL2 (p : ℕ) (P : Polynomial (ZMod p)) : Polynomial (ZMod p) :=
  let t1 := theta P
  let inv2 : ZMod p := (2 : ZMod p)⁻¹
  let sh1 := C 3 * t1 + C (3 * inv2) * P
  C 3 * t1 - C 64 * X * sh1

lemma coeff_pfL0 {p : ℕ} (P : Polynomial (ZMod p)) (k : ℕ) :
    (pfL0 p P).coeff k =
      (k : ZMod p) ^ 3 * P.coeff k -
      if k = 0 then 0 else 64 * (((k - 1 : ℕ) : ZMod p) + (2 : ZMod p)⁻¹) ^ 3 * P.coeff (k - 1) := by
  unfold pfL0
  cases k with
  | zero =>
    simp [coeff_theta]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_sub, coeff_add,
      coeff_C_mul, coeff_X_mul, coeff_theta, mul_assoc]
    ring

lemma coeff_pfL1 {p : ℕ} (P : Polynomial (ZMod p)) (k : ℕ) :
    (pfL1 p P).coeff k =
      3 * (k : ZMod p) ^ 2 * P.coeff k -
      if k = 0 then 0 else 64 * (3 * (((k - 1 : ℕ) : ZMod p) + (2 : ZMod p)⁻¹) ^ 2) * P.coeff (k - 1) := by
  unfold pfL1
  cases k with
  | zero =>
    simp [coeff_theta]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_sub, coeff_add,
      coeff_C_mul, coeff_X_mul, coeff_theta, mul_assoc]
    ring

lemma coeff_pfL2 {p : ℕ} (P : Polynomial (ZMod p)) (k : ℕ) :
    (pfL2 p P).coeff k =
      3 * (k : ZMod p) * P.coeff k -
      if k = 0 then 0 else 64 * (3 * (((k - 1 : ℕ) : ZMod p) + (2 : ZMod p)⁻¹)) * P.coeff (k - 1) := by
  unfold pfL2
  cases k with
  | zero =>
    simp [coeff_theta]
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_sub, coeff_add,
      coeff_C_mul, coeff_X_mul, coeff_theta, mul_assoc]
    ring

lemma half_add_inv2_eq_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (((p - 1) / 2 : ℕ) : ZMod p) + (2 : ZMod p)⁻¹ = 0 := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have h2m : 2 * ((p - 1) / 2) + 1 = p := by omega
  have hp0 : ((2 * ((p - 1) / 2) + 1 : ℕ) : ZMod p) = 0 := by rw [h2m, ZMod.natCast_self]
  push_cast at hp0
  apply mul_left_cancel₀ h2ne
  linear_combination hp0 + h2inv

lemma pfL0_polyG0 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) : pfL0 p (polyG0 p) = 0 := by
  ext k
  rw [coeff_pfL0, coeff_zero]
  cases k with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_polyG0]
    by_cases hr : r < (p - 1) / 2
    · simp only [show r + 1 ≤ (p - 1) / 2 by omega, show r ≤ (p - 1) / 2 by omega, ↓reduceIte]
      have := g0Coeff_succ hp5 r
      linear_combination this
    · by_cases hreq : r = (p - 1) / 2
      · subst hreq
        simp only [show ¬ ((p - 1) / 2 + 1 ≤ (p - 1) / 2) by omega, le_refl, ↓reduceIte,
          half_add_inv2_eq_zero hp5]
        ring
      · simp only [show ¬ (r + 1 ≤ (p - 1) / 2) by omega, show ¬ (r ≤ (p - 1) / 2) by omega,
          ↓reduceIte]
        ring

lemma pfL_polyG1 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    pfL0 p (polyG1 p) + pfL1 p (polyG0 p) = 0 := by
  ext k
  rw [coeff_add, coeff_pfL0, coeff_pfL1, coeff_zero]
  cases k with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_polyG0, coeff_polyG1]
    by_cases hr : r < (p - 1) / 2
    · simp only [show r + 1 ≤ (p - 1) / 2 by omega, show r ≤ (p - 1) / 2 by omega, ↓reduceIte]
      have := g1Coeff_succ hp5 hr
      push_cast at this ⊢
      linear_combination this
    · by_cases hreq : r = (p - 1) / 2
      · subst hreq
        simp only [show ¬ ((p - 1) / 2 + 1 ≤ (p - 1) / 2) by omega, le_refl, ↓reduceIte,
          half_add_inv2_eq_zero hp5]
        ring
      · simp only [show ¬ (r + 1 ≤ (p - 1) / 2) by omega, show ¬ (r ≤ (p - 1) / 2) by omega,
          ↓reduceIte]
        ring

lemma pfL_polyG2 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    pfL0 p (polyG2 p) + pfL1 p (polyG1 p) + pfL2 p (polyG0 p) = 0 := by
  ext k
  rw [coeff_add, coeff_add, coeff_pfL0, coeff_pfL1, coeff_pfL2, coeff_zero]
  cases k with
  | zero => simp
  | succ r =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, coeff_polyG0, coeff_polyG1, coeff_polyG2]
    by_cases hr : r < (p - 1) / 2
    · simp only [show r + 1 ≤ (p - 1) / 2 by omega, show r ≤ (p - 1) / 2 by omega, ↓reduceIte]
      have := g2Coeff_succ hp5 hr
      push_cast at this ⊢
      linear_combination this
    · by_cases hreq : r = (p - 1) / 2
      · subst hreq
        simp only [show ¬ ((p - 1) / 2 + 1 ≤ (p - 1) / 2) by omega, le_refl, ↓reduceIte,
          half_add_inv2_eq_zero hp5]
        ring
      · simp only [show ¬ (r + 1 ≤ (p - 1) / 2) by omega, show ¬ (r ≤ (p - 1) / 2) by omega,
          ↓reduceIte]
        ring

/-! ### Part 4: The 3rd-order polynomial Wronskian $W_3(X) = (1 - 64 X)^{(3p - 3)/2}$ -/

noncomputable def wronskian3 (p : ℕ) : Polynomial (ZMod p) :=
  let g0 := polyG0 p
  let g1 := polyG1 p
  let g2 := polyG2 p
  let r10 := theta g0
  let r11 := theta g1 + g0
  let r12 := theta g2 + g1
  let r20 := theta r10
  let r21 := theta r11 + r10
  let r22 := theta r12 + r11
  g0 * (r11 * r22 - r12 * r21) - g1 * (r10 * r22 - r12 * r20) + g2 * (r10 * r21 - r11 * r20)

lemma natDegree_wronskian3_le (p : ℕ) : (wronskian3 p).natDegree ≤ 3 * ((p - 1) / 2) := by
  unfold wronskian3
  set m := (p - 1) / 2
  have h0 : (polyG0 p).natDegree ≤ m := natDegree_polyG0_le p
  have h1 : (polyG1 p).natDegree ≤ m := natDegree_polyG1_le p
  have h2 : (polyG2 p).natDegree ≤ m := natDegree_polyG2_le p
  have hr10 : (theta (polyG0 p)).natDegree ≤ m := (natDegree_theta_le _).trans h0
  have hr11 : (theta (polyG1 p) + polyG0 p).natDegree ≤ m :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans h1) h0)
  have hr12 : (theta (polyG2 p) + polyG1 p).natDegree ≤ m :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans h2) h1)
  have hr20 : (theta (theta (polyG0 p))).natDegree ≤ m := (natDegree_theta_le _).trans hr10
  have hr21 : (theta (theta (polyG1 p) + polyG0 p) + theta (polyG0 p)).natDegree ≤ m :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans hr11) hr10)
  have hr22 : (theta (theta (polyG2 p) + polyG1 p) + (theta (polyG1 p) + polyG0 p)).natDegree ≤ m :=
    (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans hr12) hr11)
  have hmul3 : ∀ A B C : Polynomial (ZMod p), A.natDegree ≤ m → B.natDegree ≤ m → C.natDegree ≤ m →
      (A * (B * C)).natDegree ≤ 3 * m := fun A B C hA hB hC =>
    (natDegree_mul_le).trans <| (Nat.add_le_add hA (natDegree_mul_le.trans (Nat.add_le_add hB hC))).trans (by omega)
  have hsub2 : ∀ A B C D : Polynomial (ZMod p),
      A.natDegree ≤ m → B.natDegree ≤ m → C.natDegree ≤ m → D.natDegree ≤ m →
      (A * B - C * D).natDegree ≤ 2 * m := fun A B C D hA hB hC hD =>
    (natDegree_sub_le _ _).trans <| max_le
      (natDegree_mul_le.trans ((Nat.add_le_add hA hB).trans (by omega)))
      (natDegree_mul_le.trans ((Nat.add_le_add hC hD).trans (by omega)))
  have hm3 : ∀ A B : Polynomial (ZMod p), A.natDegree ≤ m → B.natDegree ≤ 2 * m →
      (A * B).natDegree ≤ 3 * m := fun A B hA hB =>
    natDegree_mul_le.trans ((Nat.add_le_add hA hB).trans (by omega))
  refine (natDegree_add_le _ _).trans (max_le ((natDegree_sub_le _ _).trans (max_le ?_ ?_)) ?_)
  · exact hm3 _ _ h0 (hsub2 _ _ _ _ hr11 hr22 hr12 hr21)
  · exact hm3 _ _ h1 (hsub2 _ _ _ _ hr10 hr22 hr12 hr20)
  · exact hm3 _ _ h2 (hsub2 _ _ _ _ hr10 hr21 hr11 hr20)

lemma wronskian3_ode {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (1 - C 64 * X) * (wronskian3 p).derivative = C 96 * wronskian3 p := by
  -- First prove (1 - 64 X) * theta W3 = 96 X * W3, then cancel X!
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  set g0 := polyG0 p
  set g1 := polyG1 p
  set g2 := polyG2 p
  set r10 := theta g0
  set r11 := theta g1 + g0
  set r12 := theta g2 + g1
  set r20 := theta r10
  set r21 := theta r11 + r10
  set r22 := theta r12 + r11
  have h64 : (C (64 : ZMod p) * C (3 * (2 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 96 := by
    rw [← map_mul]; congr 1; linear_combination 96 * h2inv
  have h48 : (C (64 : ZMod p) * C (3 * (2 : ZMod p)⁻¹ ^ 2) : Polynomial (ZMod p)) = C 48 := by
    rw [← map_mul]; congr 1
    have h4 : (4 : ZMod p) * (2 : ZMod p)⁻¹ ^ 2 = 1 := by linear_combination (2 * (2 : ZMod p)⁻¹ + 1) * h2inv
    linear_combination 48 * h4
  have h8 : (C (64 : ZMod p) * C ((2 : ZMod p)⁻¹ ^ 3) : Polynomial (ZMod p)) = C 8 := by
    rw [← map_mul]; congr 1
    have h8i : (8 : ZMod p) * (2 : ZMod p)⁻¹ ^ 3 = 1 := by
      calc (8 : ZMod p) * (2 : ZMod p)⁻¹ ^ 3 = (2 * (2 : ZMod p)⁻¹) ^ 3 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    linear_combination 8 * h8i
  have h192 : (C (64 : ZMod p) * C (6 * (2 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 192 := by
    rw [← map_mul]; congr 1; linear_combination 192 * h2inv
  have hode0 : (1 - C 64 * X) * theta r20 =
      C 96 * X * r20 + C 48 * X * r10 + C 8 * X * g0 := by
    have h := pfL0_polyG0 hp5
    unfold pfL0 at h
    change theta r20 - C 64 * X * (theta r20 + C (3 * (2 : ZMod p)⁻¹) * r20 +
      C (3 * (2 : ZMod p)⁻¹ ^ 2) * r10 + C ((2 : ZMod p)⁻¹ ^ 3) * g0) = 0 at h
    linear_combination h + X * r20 * h64 + X * r10 * h48 + X * g0 * h8
  have hode1 : (1 - C 64 * X) * (theta r21 + r20) =
      C 96 * X * r21 + C 48 * X * r11 + C 8 * X * g1 := by
    have h := pfL_polyG1 hp5
    unfold pfL0 pfL1 at h
    have hr21_eq : theta r21 + r20 = theta (theta (theta g1)) + 3 * theta (theta g0) := by
      simp only [r21, r20, r11, r10, theta_add]; ring
    have hr21_def : r21 = theta (theta g1) + 2 * theta g0 := by
      simp only [r21, r11, r10, theta_add]; ring
    rw [hr21_eq, hr21_def]
    simp only [r11] at h ⊢
    simp only [map_ofNat] at h h64 h48 h8 h192 ⊢
    linear_combination h +
      X * (theta (theta g1)) * h64 + X * (theta g0) * h192 +
      X * (theta g1) * h48 + X * g0 * h48 + X * g1 * h8
  have hode2 : (1 - C 64 * X) * (theta r22 + r21) =
      C 96 * X * r22 + C 48 * X * r12 + C 8 * X * g2 := by
    have h := pfL_polyG2 hp5
    unfold pfL0 pfL1 pfL2 at h
    have hr22_eq : theta r22 + r21 =
        theta (theta (theta g2)) + 3 * theta (theta g1) + 3 * theta g0 := by
      simp only [r22, r21, r12, r11, r10, theta_add]; ring
    have hr22_def : r22 = theta (theta g2) + 2 * theta g1 + g0 := by
      simp only [r22, r12, r11, theta_add]; ring
    rw [hr22_eq, hr22_def]
    simp only [r12] at h ⊢
    simp only [map_ofNat] at h h64 h48 h8 h192 ⊢
    linear_combination h +
      X * (theta (theta g2)) * h64 + X * (theta g1) * h192 + X * g0 * h64 +
      X * (theta g2) * h48 + X * g1 * h48 + X * g2 * h8
  -- Now differentiate W3 via theta!
  have hthetaW : (1 - C 64 * X) * theta (wronskian3 p) = C 96 * X * wronskian3 p := by
    change (1 - C 64 * X) * theta (g0 * (r11 * r22 - r12 * r21) -
        g1 * (r10 * r22 - r12 * r20) + g2 * (r10 * r21 - r11 * r20)) =
      C 96 * X * (g0 * (r11 * r22 - r12 * r21) -
        g1 * (r10 * r22 - r12 * r20) + g2 * (r10 * r21 - r11 * r20))
    simp only [theta_add, theta_sub, theta_mul]
    have hg0' : theta g0 = r10 := rfl
    have hg1' : theta g1 = r11 - g0 := by simp [r11]
    have hg2' : theta g2 = r12 - g1 := by simp [r12]
    have hr10' : theta r10 = r20 := rfl
    have hr11' : theta r11 = r21 - r10 := by simp [r21]
    have hr12' : theta r12 = r22 - r11 := by simp [r22]
    rw [hg0', hg1', hg2', hr10', hr11', hr12']
    linear_combination
      (g1 * r12 - g2 * r11) * hode0 +
      (g2 * r10 - g0 * r12) * hode1 +
      (g0 * r11 - g1 * r10) * hode2
  -- Cancel X from (1 - 64 X) * (X * W3') = 96 X * W3!
  have hX : X * ((1 - C 64 * X) * (wronskian3 p).derivative - C 96 * wronskian3 p) = 0 := by
    unfold theta at hthetaW
    linear_combination hthetaW
  have hXne : (X : Polynomial (ZMod p)) ≠ 0 := Polynomial.X_ne_zero
  exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left hXne)

lemma wronskian3_eval_zero {p : ℕ} [Fact p.Prime] (_hp5 : 5 ≤ p) :
    (wronskian3 p).eval 0 = 1 := by
  have hg0 : (polyG0 p).eval 0 = 1 := by
    rw [← coeff_zero_eq_eval_zero, coeff_polyG0, if_pos (Nat.zero_le _)]; simp [g0Coeff]
  have hg1 : (polyG1 p).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_polyG1, if_pos (Nat.zero_le _)]; simp [g1Coeff, harm1]
  have hg2 : (polyG2 p).eval 0 = 0 := by
    rw [← coeff_zero_eq_eval_zero, coeff_polyG2, if_pos (Nat.zero_le _)]; simp [g2Coeff, harm1, harm2]
  have hth0 : ∀ P : Polynomial (ZMod p), (theta P).eval 0 = 0 := fun P => by
    unfold theta; simp
  unfold wronskian3
  simp [eval_add, eval_sub, eval_mul, hth0, hg0, hg1, hg2]

lemma centralBinom_half_mod_p {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (Nat.choose (2 * ((p - 1) / 2)) ((p - 1) / 2) : ZMod p) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have h2m : 2 * ((p - 1) / 2) = p - 1 := by omega
  rw [h2m]
  -- Standard induction: C(p - 1, k) = (-1)^k in ZMod p for k < p!
  have hchoose : ∀ k : ℕ, k < p → (Nat.choose (p - 1) k : ZMod p) = (-1 : ZMod p) ^ k := by
    intro k hk
    induction k with
    | zero => simp
    | succ k ih =>
      have hk_lt : k < p := by omega
      have h1 : (k + 1) * Nat.choose (p - 1) (k + 1) = (p - 1 - k) * Nat.choose (p - 1) k := by
        have h2 := Nat.choose_succ_right_eq (p - 1) k
        linarith
      have hz := congrArg (fun n : ℕ => (n : ZMod p)) h1
      push_cast at hz
      have hp_sub : ((p - 1 - k : ℕ) : ZMod p) = -((k + 1 : ℕ) : ZMod p) := by
        have hsum : (p - 1 - k) + (k + 1) = p := by omega
        have := congrArg (fun n : ℕ => (n : ZMod p)) hsum
        rw [ZMod.natCast_self] at this
        push_cast at this ⊢
        linear_combination this
      rw [hp_sub, ih hk_lt] at hz
      have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_pos_lt (by omega) (by omega)
      apply mul_left_cancel₀ hne
      push_cast at hz ⊢
      rw [hz, pow_succ]
      ring
  exact hchoose ((p - 1) / 2) (by omega)

lemma wronskian3_lead_coeff {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    (wronskian3 p).coeff (3 * ((p - 1) / 2)) = (-1 : ZMod p) ^ ((p - 1) / 2) := by
  set m := (p - 1) / 2
  set g0 := polyG0 p
  set g1 := polyG1 p
  set g2 := polyG2 p
  set r10 := theta g0
  set r11 := theta g1 + g0
  set r12 := theta g2 + g1
  set r20 := theta r10
  set r21 := theta r11 + r10
  set r22 := theta r12 + r11
  have h0 : g0.natDegree ≤ m := natDegree_polyG0_le p
  have h1 : g1.natDegree ≤ m := natDegree_polyG1_le p
  have h2 : g2.natDegree ≤ m := natDegree_polyG2_le p
  have hr10 : r10.natDegree ≤ m := (natDegree_theta_le _).trans h0
  have hr11 : r11.natDegree ≤ m := (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans h1) h0)
  have hr12 : r12.natDegree ≤ m := (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans h2) h1)
  have hr20 : r20.natDegree ≤ m := (natDegree_theta_le _).trans hr10
  have hr21 : r21.natDegree ≤ m := (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans hr11) hr10)
  have hr22 : r22.natDegree ≤ m := (natDegree_add_le _ _).trans (max_le ((natDegree_theta_le _).trans hr12) hr11)
  have hcoeff_mul : ∀ A B : Polynomial (ZMod p), ∀ d1 d2 : ℕ,
      A.natDegree ≤ d1 → B.natDegree ≤ d2 → (A * B).coeff (d1 + d2) = A.coeff d1 * B.coeff d2 := by
    intro A B d1 d2 hA hB
    rw [coeff_mul]
    rw [Finset.sum_eq_single (d1, d2)]
    · intro ⟨i, j⟩ hij hne
      rw [Finset.mem_antidiagonal] at hij
      by_cases hi : d1 < i
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA hi), zero_mul]
      · have hj : d2 < j := by
          by_contra hle
          have hi_eq : i = d1 := by omega
          have hj_eq : j = d2 := by omega
          exact hne (Prod.ext hi_eq hj_eq)
        rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB hj), mul_zero]
    · intro hnot
      exact absurd (Finset.mem_antidiagonal.mpr (rfl : d1 + d2 = d1 + d2)) hnot
  have h3m : 3 * m = m + (m + m) := by omega
  have hsub_deg : ∀ A B C D : Polynomial (ZMod p),
      A.natDegree ≤ m → B.natDegree ≤ m → C.natDegree ≤ m → D.natDegree ≤ m →
      (A * B - C * D).natDegree ≤ m + m := fun A B C D hA hB hC hD =>
    (natDegree_sub_le _ _).trans (max_le (natDegree_mul_le.trans (Nat.add_le_add hA hB))
      (natDegree_mul_le.trans (Nat.add_le_add hC hD)))
  have htop : (wronskian3 p).coeff (3 * m) =
      g0.coeff m * (r11.coeff m * r22.coeff m - r12.coeff m * r21.coeff m) -
      g1.coeff m * (r10.coeff m * r22.coeff m - r12.coeff m * r20.coeff m) +
      g2.coeff m * (r10.coeff m * r21.coeff m - r11.coeff m * r20.coeff m) := by
    unfold wronskian3
    rw [h3m, coeff_add, coeff_sub,
      hcoeff_mul g0 _ m (m + m) h0 (hsub_deg _ _ _ _ hr11 hr22 hr12 hr21),
      hcoeff_mul g1 _ m (m + m) h1 (hsub_deg _ _ _ _ hr10 hr22 hr12 hr20),
      hcoeff_mul g2 _ m (m + m) h2 (hsub_deg _ _ _ _ hr10 hr21 hr11 hr20)]
    simp only [coeff_sub,
      hcoeff_mul r11 r22 m m hr11 hr22, hcoeff_mul r12 r21 m m hr12 hr21,
      hcoeff_mul r10 r22 m m hr10 hr22, hcoeff_mul r12 r20 m m hr12 hr20,
      hcoeff_mul r10 r21 m m hr10 hr21, hcoeff_mul r11 r20 m m hr11 hr20]
  rw [htop]
  -- Now simplify r1i.coeff m and r2i.coeff m via coeff_theta!
  have hc_r10 : r10.coeff m = (m : ZMod p) * g0.coeff m := coeff_theta g0 m
  have hc_r11 : r11.coeff m = (m : ZMod p) * g1.coeff m + g0.coeff m := by
    simp [r11, coeff_add, coeff_theta]
  have hc_r12 : r12.coeff m = (m : ZMod p) * g2.coeff m + g1.coeff m := by
    simp [r12, coeff_add, coeff_theta]
  have hc_r20 : r20.coeff m = (m : ZMod p) ^ 2 * g0.coeff m := by
    simp [r20, coeff_theta, hc_r10]; ring
  have hc_r21 : r21.coeff m = (m : ZMod p) ^ 2 * g1.coeff m + 2 * (m : ZMod p) * g0.coeff m := by
    simp [r21, coeff_add, coeff_theta, hc_r11, hc_r10]; ring
  have hc_r22 : r22.coeff m = (m : ZMod p) ^ 2 * g2.coeff m + 2 * (m : ZMod p) * g1.coeff m + g0.coeff m := by
    simp [r22, coeff_add, coeff_theta, hc_r12, hc_r11]; ring
  rw [hc_r10, hc_r11, hc_r12, hc_r20, hc_r21, hc_r22]
  have hdet : g0.coeff m * (((m : ZMod p) * g1.coeff m + g0.coeff m) *
        ((m : ZMod p) ^ 2 * g2.coeff m + 2 * (m : ZMod p) * g1.coeff m + g0.coeff m) -
        ((m : ZMod p) * g2.coeff m + g1.coeff m) *
        ((m : ZMod p) ^ 2 * g1.coeff m + 2 * (m : ZMod p) * g0.coeff m)) -
      g1.coeff m * ((m : ZMod p) * g0.coeff m *
        ((m : ZMod p) ^ 2 * g2.coeff m + 2 * (m : ZMod p) * g1.coeff m + g0.coeff m) -
        ((m : ZMod p) * g2.coeff m + g1.coeff m) * ((m : ZMod p) ^ 2 * g0.coeff m)) +
      g2.coeff m * ((m : ZMod p) * g0.coeff m *
        ((m : ZMod p) ^ 2 * g1.coeff m + 2 * (m : ZMod p) * g0.coeff m) -
        ((m : ZMod p) * g1.coeff m + g0.coeff m) * ((m : ZMod p) ^ 2 * g0.coeff m)) =
      (g0.coeff m) ^ 3 := by ring
  rw [hdet]
  have hg0m : g0.coeff m = (-1 : ZMod p) ^ m := by
    simp only [g0, coeff_polyG0, m, le_refl, ↓reduceIte, g0Coeff]
    rw [centralBinom_half_mod_p hp5, ← pow_mul, mul_comm m 3, pow_mul]
    have : ((-1 : ZMod p) ^ 3) = -1 := by norm_num
    rw [this]
  rw [hg0m, ← pow_mul, mul_comm m 3, pow_mul]
  have : ((-1 : ZMod p) ^ 3) = -1 := by norm_num
  rw [this]

private lemma natDegree_one_sub_C64_X_le {p : ℕ} :
    (1 - C (64 : ZMod p) * X).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le

/-- **Exact 3rd-order Wronskian identity in `(ZMod p)[X]`:**
$W_3(X) = (1 - 64 X)^{(3p - 3)/2}$ for every prime $p \ge 5$. -/
theorem wronskian3_eq {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) :
    wronskian3 p = (1 - C 64 * X) ^ (3 * ((p - 1) / 2)) := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  set R : Polynomial (ZMod p) := wronskian3 p * (1 - C 64 * X) ^ (m + 2)
  have hR_deriv : R.derivative = 0 := by
    have hode := wronskian3_ode hp5
    have hgen : ∀ W : Polynomial (ZMod p), (1 - C 64 * X) * W.derivative = C 96 * W →
        (W * (1 - C 64 * X) ^ (m + 2)).derivative = 0 := by
      intro W hW
      simp only [derivative_mul, derivative_pow, derivative_sub, derivative_one, derivative_C,
        derivative_X, mul_one, zero_mul, zero_add, zero_sub, mul_neg]
      have hm2 : ((m + 2 : ℕ) : ZMod p) * (-64 : ZMod p) = -96 := by
        have h2m' : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [h2m, ZMod.natCast_self]
        push_cast at h2m' ⊢
        linear_combination -32 * h2m'
      have hpow : (1 - C 64 * X : Polynomial (ZMod p)) ^ (m + 2) =
          (1 - C 64 * X) * (1 - C 64 * X) ^ (m + 1) := by
        rw [show m + 2 = (m + 1) + 1 by omega, pow_succ']
      rw [show m + 2 - 1 = m + 1 by omega, hpow]
      have hm2C : (C ((m + 2 : ℕ) : ZMod p) * (-C 64) : Polynomial (ZMod p)) = C (-96 : ZMod p) := by
        rw [← map_neg, ← map_mul, hm2]
      calc W.derivative * ((1 - C 64 * X) * (1 - C 64 * X) ^ (m + 1)) +
            -(W * (C ((m + 2 : ℕ) : ZMod p) * (1 - C 64 * X) ^ (m + 1) * C 64))
          = ((1 - C 64 * X) * W.derivative) * (1 - C 64 * X) ^ (m + 1) +
            W * (C ((m + 2 : ℕ) : ZMod p) * (-C 64)) * (1 - C 64 * X) ^ (m + 1) := by ring
        _ = (C 96 * W) * (1 - C 64 * X) ^ (m + 1) +
            W * C (-96 : ZMod p) * (1 - C 64 * X) ^ (m + 1) := by rw [hW, hm2C]
        _ = 0 := by rw [map_neg]; ring
    exact hgen (wronskian3 p) hode
  -- Since R' = 0 and deg R ≤ 2*p, R = c0 + c1*X^p + c2*X^(2p) = (c0 + c1*X + c2*X^2)^p!
  have hR_deg : R.natDegree ≤ 2 * p := by
    have h1 := natDegree_wronskian3_le p
    have h2 : ((1 - C 64 * X : Polynomial (ZMod p)) ^ (m + 2)).natDegree ≤ m + 2 := by
      refine natDegree_pow_le.trans ?_
      have := natDegree_one_sub_C64_X_le (p := p)
      nlinarith
    exact natDegree_mul_le.trans ((Nat.add_le_add h1 h2).trans (by omega))
  have hR_coeff0 : ∀ k : ℕ, ¬ p ∣ k → R.coeff k = 0 := by
    intro k hk
    cases k with
    | zero => exact absurd (dvd_zero p) hk
    | succ k =>
      have hd : R.derivative.coeff k = 0 := by rw [hR_deriv, coeff_zero]
      rw [coeff_derivative] at hd
      have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
        intro h0
        exact hk ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)
      push_cast at hne
      exact (mul_eq_zero.mp hd).resolve_right hne
  set c0 : ZMod p := R.coeff 0
  set c1 : ZMod p := R.coeff p
  set c2 : ZMod p := R.coeff (2 * p)
  set Q : Polynomial (ZMod p) := C c0 + C c1 * X + C c2 * X ^ 2
  have hR_eq_Qp : R = Q ^ p := by
    have hQp : Q ^ p = C c0 + C c1 * X ^ p + C c2 * X ^ (2 * p) := by
      simp only [Q]
      rw [add_pow_char, add_pow_char, mul_pow, mul_pow, ← Polynomial.C_pow, ← Polynomial.C_pow, ← Polynomial.C_pow,
        ZMod.pow_card, ZMod.pow_card, ZMod.pow_card, ← pow_mul, mul_comm 2 p]
    rw [hQp]
    ext k
    simp only [coeff_add, coeff_C, coeff_C_mul, coeff_X_pow]
    by_cases hk0 : k = 0
    · rw [hk0]
      simp [c0, show (0 : ℕ) ≠ p by omega, show (0 : ℕ) ≠ 2 * p by omega]
    · by_cases hkp : k = p
      · rw [hkp]
        simp [c1, show p ≠ 0 by omega, show p ≠ 2 * p by omega]
      · by_cases hk2p : k = 2 * p
        · rw [hk2p]
          simp [c2, show 2 * p ≠ 0 by omega, show 2 * p ≠ p by omega]
        · have hR0 : R.coeff k = 0 := by
            by_cases hle : k ≤ 2 * p
            · apply hR_coeff0
              intro hdvd
              obtain ⟨q, rfl⟩ := hdvd
              have : q ≤ 2 := by nlinarith
              interval_cases q <;> omega
            · exact coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hR_deg (by omega))
          rw [hR0]
          simp [hk0, hkp, hk2p]
  have h64ne : (64 : ZMod p) ≠ 0 := by
    have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
    have : (64 : ZMod p) = (2 : ZMod p) ^ 6 := by norm_num
    rw [this]; exact pow_ne_zero 6 h2ne
  have h64inv : (64 : ZMod p) * (64 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h64ne
  have hQ_root : Q.eval (64 : ZMod p)⁻¹ = 0 := by
    have hRp : R.eval (64 : ZMod p)⁻¹ = 0 := by
      simp only [R, eval_mul, eval_pow, eval_sub, eval_one, eval_C, eval_X, h64inv, sub_self,
        zero_pow (show m + 2 ≠ 0 by omega), mul_zero]
    rw [hR_eq_Qp, eval_pow] at hRp
    exact eq_zero_of_pow_eq_zero hRp
  set a : ZMod p := c0
  set b : ZMod p := -(64 : ZMod p)⁻¹ * c2
  have hQ_fac : Q = (1 - C 64 * X) * (C a + C b * X) := by
    have hroot : c0 + c1 * (64 : ZMod p)⁻¹ + c2 * (64 : ZMod p)⁻¹ ^ 2 = 0 := by
      simpa [Q] using hQ_root
    have hc1_eq : c1 = -64 * c0 + b := by
      simp only [b]
      linear_combination 64 * hroot - (c1 + c2 * (64 : ZMod p)⁻¹) * h64inv
    have h64b : (-64 : ZMod p) * b = c2 := by
      simp only [b]; linear_combination c2 * h64inv
    simp only [Q, a]
    rw [hc1_eq, ← h64b]
    simp only [map_add, map_neg, map_mul, map_ofNat]
    ring
  -- Cancel (1 - 64 X)^(m + 2) from R = (1 - 64 X)^p * (C a + C b * X)^p!
  have hW_fac : wronskian3 p = (1 - C 64 * X) ^ (m - 1) * (C a + C b * X) ^ p := by
    have h1 : wronskian3 p * (1 - C 64 * X) ^ (m + 2) =
        ((1 - C 64 * X) ^ (m - 1) * (C a + C b * X) ^ p) * (1 - C 64 * X) ^ (m + 2) := by
      have hp_split : p = (m - 1) + (m + 2) := by omega
      calc wronskian3 p * (1 - C 64 * X) ^ (m + 2)
          = Q ^ p := hR_eq_Qp
        _ = (1 - C 64 * X) ^ p * (C a + C b * X) ^ p := by rw [hQ_fac, mul_pow]
        _ = ((1 - C 64 * X) ^ (m - 1) * (1 - C 64 * X) ^ (m + 2)) * (C a + C b * X) ^ p := by
              rw [← pow_add, ← hp_split]
        _ = ((1 - C 64 * X) ^ (m - 1) * (C a + C b * X) ^ p) * (1 - C 64 * X) ^ (m + 2) := by ring
    have hne : (1 - C 64 * X : Polynomial (ZMod p)) ^ (m + 2) ≠ 0 := by
      apply pow_ne_zero
      intro h0
      have := congrArg (Polynomial.eval 0) h0
      simp at this
    exact mul_right_cancel₀ hne h1
  -- Pin a = 1 from W3(0) = 1!
  have ha_eq : a = 1 := by
    have h0 := congrArg (Polynomial.eval 0) hW_fac
    rw [wronskian3_eval_zero hp5] at h0
    simp only [eval_mul, eval_pow, eval_sub, eval_add, eval_one, eval_C, eval_X, mul_zero,
      sub_zero, one_pow, add_zero, one_mul, ZMod.pow_card] at h0
    exact h0.symm
  -- Pin b = -64 from coeff (3 * m)!
  have hb_eq : b = -64 := by
    have hlead := congrArg (fun P : Polynomial (ZMod p) => P.coeff (3 * m)) hW_fac
    rw [wronskian3_lead_coeff hp5, ha_eq] at hlead
    have hpow_p : (C (1 : ZMod p) + C b * X) ^ p = 1 + C b * X ^ p := by
      rw [add_pow_char, map_one, one_pow, mul_pow, ← Polynomial.C_pow, ZMod.pow_card]
    rw [hpow_p] at hlead
    have hdeg1 : ((1 - C 64 * X : Polynomial (ZMod p)) ^ (m - 1)).natDegree ≤ m - 1 := by
      refine natDegree_pow_le.trans ?_
      have := natDegree_one_sub_C64_X_le (p := p)
      nlinarith
    have hcoeff_rhs : ((1 - C 64 * X : Polynomial (ZMod p)) ^ (m - 1) * (1 + C b * X ^ p)).coeff (3 * m) =
        (-64 : ZMod p) ^ (m - 1) * b := by
      rw [mul_add, mul_one, coeff_add]
      have h1 : ((1 - C 64 * X : Polynomial (ZMod p)) ^ (m - 1)).coeff (3 * m) = 0 :=
        coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdeg1 (by omega))
      rw [h1, zero_add]
      have h3m_eq : 3 * m = (m - 1) + p := by omega
      rw [h3m_eq, ← mul_assoc, mul_comm _ (C b), mul_assoc, coeff_C_mul, coeff_mul_X_pow]
      have htop_lin : ∀ k : ℕ, ((1 - C 64 * X : Polynomial (ZMod p)) ^ k).coeff k = (-64 : ZMod p) ^ k := by
        intro k
        induction k with
        | zero => simp
        | succ k ih =>
          rw [pow_succ, mul_sub, mul_one, coeff_sub]
          have hdegk : ((1 - C 64 * X : Polynomial (ZMod p)) ^ k).natDegree ≤ k := by
            refine natDegree_pow_le.trans ?_
            have := natDegree_one_sub_C64_X_le (p := p)
            nlinarith
          have h0 : ((1 - C 64 * X : Polynomial (ZMod p)) ^ k).coeff (k + 1) = 0 :=
            coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hdegk (by omega))
          rw [h0, zero_sub, ← mul_assoc, mul_comm _ (C 64), mul_assoc, coeff_C_mul, coeff_mul_X, ih, pow_succ]
          ring
      rw [htop_lin (m - 1)]; ring
    rw [hcoeff_rhs] at hlead
    have h64_pow : (-64 : ZMod p) ^ (m - 1) * (-64 : ZMod p) = (-1 : ZMod p) ^ m := by
      rw [← pow_succ, show m - 1 + 1 = m by omega]
      have h8ne : (8 : ZMod p) ≠ 0 := by
        have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
        have : (8 : ZMod p) = (2 : ZMod p) ^ 3 := by norm_num
        rw [this]; exact pow_ne_zero 3 h2ne
      have h8f : (8 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h8ne
      calc (-64 : ZMod p) ^ m = ((-1 : ZMod p) * (8 : ZMod p) ^ 2) ^ m := by norm_num
        _ = (-1 : ZMod p) ^ m * (8 : ZMod p) ^ (2 * m) := by rw [mul_pow, ← pow_mul]
        _ = (-1 : ZMod p) ^ m := by rw [show 2 * m = p - 1 by omega, h8f, mul_one]
    have hne : (-64 : ZMod p) ^ (m - 1) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr h64ne)
    exact mul_left_cancel₀ hne (hlead.symm.trans h64_pow.symm)
  rw [hW_fac, ha_eq, hb_eq, map_one, map_neg, neg_mul, ← sub_eq_add_neg, ← pow_add]
  congr 1; omega

/-! ### Part 5: Clausen $t$-deformation and 2nd-order Wronskian ($p \equiv 1, 3 \pmod 4$) -/

/-- Rising-factorial ratio $P_0(k) = \left(\frac{(a)_k}{k!}\right)^2 64^k$ in `ZMod p`. -/
def clausenP0Coeff (p : ℕ) (a : ZMod p) : ℕ → ZMod p
  | 0 => 1
  | k + 1 =>
    clausenP0Coeff p a k * (a + (k : ZMod p)) ^ 2 * 64 * (((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹

/-- $t$-derivative coefficient $P_1(k) = P_0(k) \sum_{i=0}^{k-1} ((a + i)^{-1} - (i + 1)^{-1})$ in `ZMod p`. -/
def clausenP1Coeff (p : ℕ) (a : ZMod p) (k : ℕ) : ZMod p :=
  clausenP0Coeff p a k *
    ∑ i ∈ Finset.range k, ((a + (i : ZMod p))⁻¹ - ((i + 1 : ℕ) : ZMod p)⁻¹)

noncomputable def clausenP0 (p : ℕ) (a : ZMod p) (d : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range (d + 1), C (clausenP0Coeff p a k) * X ^ k

noncomputable def clausenP1 (p : ℕ) (a : ZMod p) (d : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range (d + 1), C (clausenP1Coeff p a k) * X ^ k

lemma clausenP_odes {p : ℕ} [Fact p.Prime] (_hp5 : 5 ≤ p) (a : ZMod p) (d : ℕ)
    (hd_lt : d < p) (had : a + (d : ZMod p) = 0)
    (ha_ne : ∀ k < d, a + (k : ZMod p) ≠ 0) :
    let P0 := clausenP0 p a d
    let P1 := clausenP1 p a d
    (theta (theta P0) - C 64 * X * (theta (theta P0) + C (2 * a) * theta P0 + C (a ^ 2) * P0) = 0) ∧
    (theta (theta P1) + theta P0 -
      C 64 * X * (theta (theta P1) + C (2 * a) * theta P1 + C (a ^ 2) * P1 +
        theta P0 + C a * P0) = 0) := by
  intro P0 P1
  have hP0c : ∀ k, P0.coeff k = if k ≤ d then clausenP0Coeff p a k else 0 :=
    fun k => coeff_poly_range d _ k
  have hP1c : ∀ k, P1.coeff k = if k ≤ d then clausenP1Coeff p a k else 0 :=
    fun k => coeff_poly_range d _ k
  have hrec0 : ∀ k < d,
      ((k + 1 : ℕ) : ZMod p) ^ 2 * clausenP0Coeff p a (k + 1) =
        64 * (a + (k : ZMod p)) ^ 2 * clausenP0Coeff p a k := by
    intro k hk
    rw [clausenP0Coeff]
    have hk_ne : ((k + 1 : ℕ) : ZMod p) ^ 2 ≠ 0 :=
      pow_ne_zero 2 (zmod_ne_zero_of_pos_lt (by omega) (by omega))
    have hinv : ((k + 1 : ℕ) : ZMod p) ^ 2 * (((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹ = 1 :=
      mul_inv_cancel₀ hk_ne
    calc ((k + 1 : ℕ) : ZMod p) ^ 2 *
          (clausenP0Coeff p a k * (a + (k : ZMod p)) ^ 2 * 64 * (((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹)
        = (64 * (a + (k : ZMod p)) ^ 2 * clausenP0Coeff p a k) *
            (((k + 1 : ℕ) : ZMod p) ^ 2 * (((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹) := by ring
      _ = 64 * (a + (k : ZMod p)) ^ 2 * clausenP0Coeff p a k := by rw [hinv, mul_one]
  have hrec1 : ∀ k < d,
      ((k + 1 : ℕ) : ZMod p) ^ 2 * clausenP1Coeff p a (k + 1) +
        ((k + 1 : ℕ) : ZMod p) * clausenP0Coeff p a (k + 1) =
      64 * ((a + (k : ZMod p)) ^ 2 * clausenP1Coeff p a k +
        (a + (k : ZMod p)) * clausenP0Coeff p a k) := by
    intro k hk
    unfold clausenP1Coeff
    rw [Finset.sum_range_succ]
    have hne_a : a + (k : ZMod p) ≠ 0 := ha_ne k hk
    have hne_b : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_pos_lt (by omega) (by omega)
    have hinv_a : (a + (k : ZMod p)) * (a + (k : ZMod p))⁻¹ = 1 := mul_inv_cancel₀ hne_a
    have hinv_b : ((k + 1 : ℕ) : ZMod p) * ((k + 1 : ℕ) : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ hne_b
    set S := ∑ i ∈ Finset.range k, ((a + (i : ZMod p))⁻¹ - ((i + 1 : ℕ) : ZMod p)⁻¹)
    linear_combination
      (S + (a + (k : ZMod p))⁻¹) * hrec0 k hk -
      ((k + 1 : ℕ) : ZMod p) * clausenP0Coeff p a (k + 1) * hinv_b +
      64 * (a + (k : ZMod p)) * clausenP0Coeff p a k * hinv_a
  constructor
  · ext k
    rw [coeff_zero]
    cases k with
    | zero => simp [coeff_theta]
    | succ k =>
      simp only [coeff_sub, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_theta, hP0c]
      by_cases hk : k < d
      · simp only [show k + 1 ≤ d by omega, show k ≤ d by omega, ↓reduceIte]
        have := hrec0 k hk; push_cast at this ⊢; linear_combination this
      · by_cases hkeq : k = d
        · rw [hkeq]
          simp only [show ¬ (d + 1 ≤ d) by omega, le_refl, ↓reduceIte]
          linear_combination -64 * clausenP0Coeff p a d * (a + (d : ZMod p)) * had
        · simp only [show ¬ (k + 1 ≤ d) by omega, show ¬ (k ≤ d) by omega, ↓reduceIte]; ring
  · ext k
    rw [coeff_zero]
    cases k with
    | zero => simp [coeff_theta]
    | succ k =>
      simp only [coeff_sub, coeff_add, mul_assoc, coeff_C_mul, coeff_X_mul, coeff_theta, hP0c, hP1c]
      by_cases hk : k < d
      · simp only [show k + 1 ≤ d by omega, show k ≤ d by omega, ↓reduceIte]
        have := hrec1 k hk; push_cast at this ⊢; linear_combination this
      · by_cases hkeq : k = d
        · rw [hkeq]
          simp only [show ¬ (d + 1 ≤ d) by omega, le_refl, ↓reduceIte]
          linear_combination -64 * ((a + (d : ZMod p)) * clausenP1Coeff p a d + clausenP0Coeff p a d) * had
        · simp only [show ¬ (k + 1 ≤ d) by omega, show ¬ (k ≤ d) by omega, ↓reduceIte]; ring

/-- Uniqueness of polynomial solutions of `(pfL0, pfL1)` of degree `≤ (p - 1) / 2` in `(ZMod p)[X]`. -/
lemma pfL_pair_unique {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (A0 A1 B0 B1 : Polynomial (ZMod p))
    (hA0d : A0.natDegree ≤ (p - 1) / 2) (hA1d : A1.natDegree ≤ (p - 1) / 2)
    (hB0d : B0.natDegree ≤ (p - 1) / 2) (hB1d : B1.natDegree ≤ (p - 1) / 2)
    (hA0 : pfL0 p A0 = 0) (hA1 : pfL0 p A1 + pfL1 p A0 = 0)
    (hB0 : pfL0 p B0 = 0) (hB1 : pfL0 p B1 + pfL1 p B0 = 0)
    (hc0 : A0.coeff 0 = B0.coeff 0) (hc1 : A1.coeff 0 = B1.coeff 0) :
    A0 = B0 ∧ A1 = B1 := by
  have hodd : p % 2 = 1 := (Fact.out : p.Prime).eq_two_or_odd.resolve_left (by omega)
  have h0_eq : A0 = B0 := by
    ext k
    induction k with
    | zero => exact hc0
    | succ k ih =>
      by_cases hk : k + 1 ≤ (p - 1) / 2
      · have hA := congrArg (fun P : Polynomial (ZMod p) => P.coeff (k + 1)) hA0
        have hB := congrArg (fun P : Polynomial (ZMod p) => P.coeff (k + 1)) hB0
        rw [coeff_pfL0, coeff_zero] at hA hB
        simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA hB
        have hne : ((k + 1 : ℕ) : ZMod p) ^ 3 ≠ 0 :=
          pow_ne_zero 3 (zmod_ne_zero_of_pos_lt (by omega) (by omega))
        apply mul_left_cancel₀ hne
        rw [ih] at hA; linear_combination hA - hB
      · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA0d (by omega)),
            coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB0d (by omega))]
  refine ⟨h0_eq, ?_⟩
  subst h0_eq
  ext k
  induction k with
  | zero => exact hc1
  | succ k ih =>
    by_cases hk : k + 1 ≤ (p - 1) / 2
    · have hA := congrArg (fun P : Polynomial (ZMod p) => P.coeff (k + 1)) hA1
      have hB := congrArg (fun P : Polynomial (ZMod p) => P.coeff (k + 1)) hB1
      rw [coeff_add, coeff_pfL0, coeff_pfL1, coeff_zero] at hA hB
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel] at hA hB
      have hne : ((k + 1 : ℕ) : ZMod p) ^ 3 ≠ 0 :=
        pow_ne_zero 3 (zmod_ne_zero_of_pos_lt (by omega) (by omega))
      apply mul_left_cancel₀ hne
      rw [ih] at hA; linear_combination hA - hB
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hA1d (by omega)),
          coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hB1d (by omega))]

/-- Uniqueness of polynomial solutions of `(1 - 64 X) W' = C c * W` of degree `< p`. -/
lemma lin_ode_unique {p : ℕ} [Fact p.Prime] (c : ZMod p) (W1 W2 : Polynomial (ZMod p))
    (hW1d : W1.natDegree < p) (hW2d : W2.natDegree < p)
    (h1 : (1 - C 64 * X) * W1.derivative = C c * W1)
    (h2 : (1 - C 64 * X) * W2.derivative = C c * W2)
    (hc0 : W1.coeff 0 = W2.coeff 0) : W1 = W2 := by
  ext k
  induction k with
  | zero => exact hc0
  | succ k ih =>
    by_cases hk : k + 1 < p
    · have hc1 := congrArg (fun P : Polynomial (ZMod p) => P.coeff k) h1
      have hc2 := congrArg (fun P : Polynomial (ZMod p) => P.coeff k) h2
      have hexp : ∀ W : Polynomial (ZMod p),
          ((1 - C 64 * X) * W.derivative).coeff k =
            ((k + 1 : ℕ) : ZMod p) * W.coeff (k + 1) - 64 * (k : ZMod p) * W.coeff k := by
        intro W
        rw [sub_mul, one_mul, coeff_sub, coeff_derivative, mul_assoc, coeff_C_mul]
        cases k with
        | zero => simp
        | succ j =>
          rw [coeff_X_mul, coeff_derivative]; push_cast; ring
      rw [hexp W1, coeff_C_mul] at hc1
      rw [hexp W2, coeff_C_mul] at hc2
      have hne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := zmod_ne_zero_of_pos_lt (by omega) hk
      apply mul_left_cancel₀ hne
      rw [ih] at hc1; linear_combination hc1 - hc2
    · rw [coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hW1d (by omega)),
          coeff_eq_zero_of_natDegree_lt (lt_of_lt_of_le hW2d (by omega))]

/-- Algebraic Clausen lift (`a = 1/4`): if `(P0, P1)` solves the 2nd-order `1/4`-ODEs,
then `(P0^2, 2*P0*P1)` solves the 3rd-order Picard-Fuchs ODEs `(pfL0, pfL1)`. -/
lemma clausen_lift_quarter {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (P0 P1 : Polynomial (ZMod p))
    (h0 : theta (theta P0) - C 64 * X * (theta (theta P0) + C (2 * (4 : ZMod p)⁻¹) * theta P0 +
      C ((4 : ZMod p)⁻¹ ^ 2) * P0) = 0)
    (h1 : theta (theta P1) + theta P0 -
      C 64 * X * (theta (theta P1) + C (2 * (4 : ZMod p)⁻¹) * theta P1 +
        C ((4 : ZMod p)⁻¹ ^ 2) * P1 + theta P0 + C (4 : ZMod p)⁻¹ * P0) = 0) :
    pfL0 p (P0 ^ 2) = 0 ∧ pfL0 p (2 * P0 * P1) + pfL1 p (P0 ^ 2) = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (by
    have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2ne)
  have h24 : (2 : ZMod p) * (4 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ := by
    apply mul_left_cancel₀ h2ne; linear_combination h4inv - h2inv
  have h4sq : (4 : ZMod p)⁻¹ ^ 2 = (2 : ZMod p)⁻¹ ^ 4 := by
    have : (4 : ZMod p)⁻¹ = (2 : ZMod p)⁻¹ ^ 2 := by
      apply mul_left_cancel₀ h2ne; linear_combination h24 - (2 : ZMod p)⁻¹ * h2inv
    rw [this]; ring
  have h0' : (1 - C 64 * X) * theta (theta P0) = C 32 * X * theta P0 + C 4 * X * P0 := by
    have c1 : (C (64 : ZMod p) * C (2 * (4 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 32 := by
      rw [← map_mul]; congr 1; linear_combination 32 * h4inv
    have c2 : (C (64 : ZMod p) * C ((4 : ZMod p)⁻¹ ^ 2) : Polynomial (ZMod p)) = C 4 := by
      rw [← map_mul]; congr 1
      have h16 : (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = 1 := by
        calc (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = (4 * (4 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h4inv, one_pow]
      linear_combination 4 * h16
    linear_combination h0 + X * theta P0 * c1 + X * P0 * c2
  have h1' : (1 - C 64 * X) * theta (theta P1) =
      C 32 * X * theta P1 + C 4 * X * P1 - (1 - C 64 * X) * theta P0 + C 16 * X * P0 := by
    have c1 : (C (64 : ZMod p) * C (2 * (4 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 32 := by
      rw [← map_mul]; congr 1; linear_combination 32 * h4inv
    have c2 : (C (64 : ZMod p) * C ((4 : ZMod p)⁻¹ ^ 2) : Polynomial (ZMod p)) = C 4 := by
      rw [← map_mul]; congr 1
      have h16 : (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = 1 := by
        calc (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = (4 * (4 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h4inv, one_pow]
      linear_combination 4 * h16
    have c3 : (C (64 : ZMod p) * C ((4 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 16 := by
      rw [← map_mul]; congr 1; linear_combination 16 * h4inv
    linear_combination h1 + X * theta P1 * c1 + X * P1 * c2 + X * P0 * c3
  have dh0 := congrArg theta h0'
  have dh1 := congrArg theta h1'
  simp only [theta_mul, theta_sub, theta_add, theta_one, theta_C, theta_X,
    zero_sub, zero_mul, zero_add] at dh0 dh1
  have h64_1 : (C (64 : ZMod p) * C (3 * (2 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 96 := by
    rw [← map_mul]; congr 1; linear_combination 96 * h2inv
  have h64_2 : (C (64 : ZMod p) * C (3 * (2 : ZMod p)⁻¹ ^ 2) : Polynomial (ZMod p)) = C 48 := by
    rw [← map_mul]; congr 1
    have h4 : (4 : ZMod p) * (2 : ZMod p)⁻¹ ^ 2 = 1 := by linear_combination (2 * (2 : ZMod p)⁻¹ + 1) * h2inv
    linear_combination 48 * h4
  have h64_3 : (C (64 : ZMod p) * C ((2 : ZMod p)⁻¹ ^ 3) : Polynomial (ZMod p)) = C 8 := by
    rw [← map_mul]; congr 1
    have h8 : (8 : ZMod p) * (2 : ZMod p)⁻¹ ^ 3 = 1 := by
      calc (8 : ZMod p) * (2 : ZMod p)⁻¹ ^ 3 = (2 * (2 : ZMod p)⁻¹) ^ 3 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    linear_combination 8 * h8
  have h64_6 : (C (64 : ZMod p) * C (6 * (2 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 192 := by
    rw [← map_mul]; congr 1; linear_combination 192 * h2inv
  have hpfL0_simp : ∀ Y : Polynomial (ZMod p),
      pfL0 p Y = (1 - C 64 * X) * theta (theta (theta Y)) -
        C 96 * X * theta (theta Y) - C 48 * X * theta Y - C 8 * X * Y := by
    intro Y; unfold pfL0
    linear_combination -X * theta (theta Y) * h64_1 - X * theta Y * h64_2 - X * Y * h64_3
  have hpfL1_simp : ∀ Y : Polynomial (ZMod p),
      pfL1 p Y = C 3 * (1 - C 64 * X) * theta (theta Y) -
        C 192 * X * theta Y - C 48 * X * Y := by
    intro Y; unfold pfL1
    linear_combination -X * theta Y * h64_6 - X * Y * h64_2
  simp only [map_ofNat] at h0' h1' dh0 dh1 hpfL0_simp hpfL1_simp
  constructor
  · rw [hpfL0_simp]
    simp only [sq, theta_mul, theta_add]
    linear_combination 2 * P0 * dh0 + 6 * theta P0 * h0'
  · rw [hpfL0_simp, hpfL1_simp]
    simp only [sq, theta_mul, theta_add, theta_two, zero_mul, zero_add]
    linear_combination
      2 * P0 * dh1 + 2 * P1 * dh0 + 6 * theta P0 * h1' + 6 * theta P1 * h0' + 4 * P0 * h0'

/-- Algebraic Clausen lift (`a = 3/4`): if `(P0, P1)` solves the 2nd-order `3/4`-ODEs,
then `((1 - 64X)*P0^2, 2*(1 - 64X)*P0*P1)` solves `(pfL0, pfL1)`. -/
lemma clausen_lift_three_quarters {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (P0 P1 : Polynomial (ZMod p))
    (h0 : theta (theta P0) - C 64 * X * (theta (theta P0) + C (2 * (3 * (4 : ZMod p)⁻¹)) * theta P0 +
      C ((3 * (4 : ZMod p)⁻¹) ^ 2) * P0) = 0)
    (h1 : theta (theta P1) + theta P0 -
      C 64 * X * (theta (theta P1) + C (2 * (3 * (4 : ZMod p)⁻¹)) * theta P1 +
        C ((3 * (4 : ZMod p)⁻¹) ^ 2) * P1 + theta P0 + C (3 * (4 : ZMod p)⁻¹) * P0) = 0) :
    pfL0 p ((1 - C 64 * X) * P0 ^ 2) = 0 ∧
    pfL0 p (2 * (1 - C 64 * X) * P0 * P1) + pfL1 p ((1 - C 64 * X) * P0 ^ 2) = 0 := by
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ (by
    have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2ne)
  have h0' : (1 - C 64 * X) * theta (theta P0) = C 96 * X * theta P0 + C 36 * X * P0 := by
    have c1 : (C (64 : ZMod p) * C (2 * (3 * (4 : ZMod p)⁻¹)) : Polynomial (ZMod p)) = C 96 := by
      rw [← map_mul]; congr 1; linear_combination 96 * h4inv
    have c2 : (C (64 : ZMod p) * C ((3 * (4 : ZMod p)⁻¹) ^ 2) : Polynomial (ZMod p)) = C 36 := by
      rw [← map_mul]; congr 1
      have h16 : (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = 1 := by
        calc (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = (4 * (4 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h4inv, one_pow]
      linear_combination 36 * h16
    linear_combination h0 + X * theta P0 * c1 + X * P0 * c2
  have h1' : (1 - C 64 * X) * theta (theta P1) =
      C 96 * X * theta P1 + C 36 * X * P1 - (1 - C 64 * X) * theta P0 + C 48 * X * P0 := by
    have c1 : (C (64 : ZMod p) * C (2 * (3 * (4 : ZMod p)⁻¹)) : Polynomial (ZMod p)) = C 96 := by
      rw [← map_mul]; congr 1; linear_combination 96 * h4inv
    have c2 : (C (64 : ZMod p) * C ((3 * (4 : ZMod p)⁻¹) ^ 2) : Polynomial (ZMod p)) = C 36 := by
      rw [← map_mul]; congr 1
      have h16 : (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = 1 := by
        calc (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = (4 * (4 : ZMod p)⁻¹) ^ 2 := by ring
          _ = 1 := by rw [h4inv, one_pow]
      linear_combination 36 * h16
    have c3 : (C (64 : ZMod p) * C (3 * (4 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 48 := by
      rw [← map_mul]; congr 1; linear_combination 48 * h4inv
    linear_combination h1 + X * theta P1 * c1 + X * P1 * c2 + X * P0 * c3
  have dh0 := congrArg theta h0'
  have dh1 := congrArg theta h1'
  simp only [theta_mul, theta_sub, theta_add, theta_one, theta_C, theta_X,
    zero_sub, zero_mul, zero_add] at dh0 dh1
  have h64_1 : (C (64 : ZMod p) * C (3 * (2 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 96 := by
    rw [← map_mul]; congr 1; linear_combination 96 * h2inv
  have h64_2 : (C (64 : ZMod p) * C (3 * (2 : ZMod p)⁻¹ ^ 2) : Polynomial (ZMod p)) = C 48 := by
    rw [← map_mul]; congr 1
    have h4 : (4 : ZMod p) * (2 : ZMod p)⁻¹ ^ 2 = 1 := by linear_combination (2 * (2 : ZMod p)⁻¹ + 1) * h2inv
    linear_combination 48 * h4
  have h64_3 : (C (64 : ZMod p) * C ((2 : ZMod p)⁻¹ ^ 3) : Polynomial (ZMod p)) = C 8 := by
    rw [← map_mul]; congr 1
    have h8 : (8 : ZMod p) * (2 : ZMod p)⁻¹ ^ 3 = 1 := by
      calc (8 : ZMod p) * (2 : ZMod p)⁻¹ ^ 3 = (2 * (2 : ZMod p)⁻¹) ^ 3 := by ring
        _ = 1 := by rw [h2inv, one_pow]
    linear_combination 8 * h8
  have h64_6 : (C (64 : ZMod p) * C (6 * (2 : ZMod p)⁻¹) : Polynomial (ZMod p)) = C 192 := by
    rw [← map_mul]; congr 1; linear_combination 192 * h2inv
  have hpfL0_simp : ∀ Y : Polynomial (ZMod p),
      pfL0 p Y = (1 - C 64 * X) * theta (theta (theta Y)) -
        C 96 * X * theta (theta Y) - C 48 * X * theta Y - C 8 * X * Y := by
    intro Y; unfold pfL0
    linear_combination -X * theta (theta Y) * h64_1 - X * theta Y * h64_2 - X * Y * h64_3
  have hpfL1_simp : ∀ Y : Polynomial (ZMod p),
      pfL1 p Y = C 3 * (1 - C 64 * X) * theta (theta Y) -
        C 192 * X * theta Y - C 48 * X * Y := by
    intro Y; unfold pfL1
    linear_combination -X * theta Y * h64_6 - X * Y * h64_2
  simp only [map_ofNat] at h0' h1' dh0 dh1 hpfL0_simp hpfL1_simp
  have hth64 : theta (64 : Polynomial (ZMod p)) = 0 := by unfold theta; simp
  constructor
  · rw [hpfL0_simp]
    simp only [sq, map_ofNat, theta_mul, theta_sub, theta_add, theta_neg, theta_one, theta_X,
      hth64, zero_sub, zero_mul, zero_add]
    linear_combination (2 * (1 - 64 * X) * P0) * dh0 +
      (6 * (1 - 64 * X) * theta P0 - 4 * 64 * X * P0) * h0'
  · rw [hpfL0_simp, hpfL1_simp]
    simp only [sq, map_ofNat, theta_mul, theta_sub, theta_add, theta_neg, theta_one, theta_X,
      theta_two, hth64, zero_sub, zero_mul, zero_add]
    linear_combination
      (2 * (1 - 64 * X) * P0) * dh1 + (2 * (1 - 64 * X) * P1) * dh0 +
      (6 * (1 - 64 * X) * theta P0 - 4 * 64 * X * P0) * h1' +
      (6 * (1 - 64 * X) * theta P1 - 4 * 64 * X * P1) * h0' +
      (4 * (1 - 64 * X) * P0) * h0'

/-- **Master `ZMod p` Wronskian Theorem:**
For any prime $p \ge 5$ with $(-7 / p) = -1$ and $S_0(p) \equiv 0 \pmod p$, we have:
`halfS1 p = 0`, `halfT1 p = 0`, and `halfS2 p * halfCr p = 1` in `ZMod p`. -/
theorem wronskian_identities_of_inert {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    (hleg : (-7 : ZMod p) ^ ((p - 1) / 2) = -1)
    (hS0 : (halfS0 p : ZMod p) = 0) :
    halfS1 p = 0 ∧ halfT1 p = 0 ∧ halfS2 p * halfCr p = 1 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
  have h2inv : (2 : ZMod p) * (2 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h2ne
  have h3ne : (3 : ZMod p) ≠ 0 := by
    simpa using zmod_ne_zero_of_pos_lt (p := p) (n := 3) (by omega) (by omega)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = (2 : ZMod p) ^ 2 := by norm_num
    rw [this]; exact pow_ne_zero 2 h2ne
  have h6ne : (6 : ZMod p) ≠ 0 := by
    have : (6 : ZMod p) = 2 * 3 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h3ne
  have h7ne : (7 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 7 p).mp h0
    exact hp7 ((Nat.prime_dvd_prime_iff_eq hp (by decide)).mp hdvd)
  have hneg63_ne : (-63 : ZMod p) ≠ 0 := by
    have : (-63 : ZMod p) = -(3 : ZMod p) ^ 2 * 7 := by norm_num
    rw [this]; exact mul_ne_zero (neg_ne_zero.mpr (pow_ne_zero 2 h3ne)) h7ne
  have hneg63_pow : (-63 : ZMod p) ^ m = -1 := by
    have h3f : (3 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h3ne
    calc (-63 : ZMod p) ^ m = ((3 : ZMod p) ^ 2 * (-7 : ZMod p)) ^ m := by norm_num
      _ = (3 : ZMod p) ^ (2 * m) * (-7 : ZMod p) ^ m := by rw [mul_pow, ← pow_mul]
      _ = -1 := by rw [show 2 * m = p - 1 by omega, h3f, one_mul, hleg]
  -- Evaluate W3(1) = (-63)^(3*m) = (-1)^3 = -1!
  have hW3_one : (wronskian3 p).eval 1 = -1 := by
    rw [wronskian3_eq hp5, eval_pow, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one]
    have : (1 - 64 : ZMod p) = -63 := by norm_num
    rw [this, show 3 * m = m * 3 by ring, pow_mul, hneg63_pow]
    norm_num
  have hG0_one : (polyG0 p).eval 1 = 0 := by rw [eval_one_polyG0, hS0]
  -- Now prove (theta G0).eval 1 = 0, G1.eval 1 = 0, and (theta G1 + G0).eval 1 = 1 by splitting on p % 4!
  have h_three : (theta (polyG0 p)).eval 1 = 0 ∧ (polyG1 p).eval 1 = 0 ∧
      (theta (polyG1 p) + polyG0 p).eval 1 = 1 := by
    have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases hmod4 with h41 | h43
    · -- Case p ≡ 1 (mod 4): a = 1/4, d = (p - 1) / 4
      set d := (p - 1) / 4
      have h4d : 4 * d + 1 = p := by omega
      set a : ZMod p := (4 : ZMod p)⁻¹
      have h4inv : (4 : ZMod p) * a = 1 := mul_inv_cancel₀ h4ne
      have had : a + (d : ZMod p) = 0 := by
        have hp0 : ((4 * d + 1 : ℕ) : ZMod p) = 0 := by rw [h4d, ZMod.natCast_self]
        push_cast at hp0
        apply mul_left_cancel₀ h4ne
        linear_combination hp0 + h4inv
      have ha_ne : ∀ k < d, a + (k : ZMod p) ≠ 0 := by
        intro k hk h0
        have h4 : ((4 * k + 1 : ℕ) : ZMod p) = 0 := by
          push_cast; linear_combination 4 * h0 - h4inv
        exact zmod_ne_zero_of_pos_lt (by omega) (by omega) h4
      set P0 := clausenP0 p a d
      set P1 := clausenP1 p a d
      have ⟨hP0_ode, hP1_ode⟩ := clausenP_odes hp5 a d (by omega) had ha_ne
      have ⟨hL0_sq, hL1_sq⟩ := clausen_lift_quarter hp5 P0 P1 hP0_ode hP1_ode
      have hP0d : P0.natDegree ≤ d :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          simp only [P0, clausenP0, coeff_poly_range]; exact if_neg (by omega)
      have hP1d : P1.natDegree ≤ d :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          simp only [P1, clausenP1, coeff_poly_range]; exact if_neg (by omega)
      have hsq_deg : (P0 ^ 2).natDegree ≤ m := by
        rw [sq]; exact natDegree_mul_le.trans ((Nat.add_le_add hP0d hP0d).trans (by omega))
      have h2_deg : (2 * P0 * P1).natDegree ≤ m := by
        have h20 : (2 * P0).natDegree ≤ d := by
          have h2d : (2 : Polynomial (ZMod p)).natDegree = 0 := by simp
          exact natDegree_mul_le.trans (by omega)
        exact natDegree_mul_le.trans ((Nat.add_le_add h20 hP1d).trans (by omega))
      have hc0 : (polyG0 p).coeff 0 = (P0 ^ 2).coeff 0 := by
        rw [coeff_polyG0, if_pos (Nat.zero_le _), sq, mul_coeff_zero]
        simp only [P0, clausenP0, coeff_poly_range, if_pos (Nat.zero_le _), g0Coeff, clausenP0Coeff]
        simp
      have hc1 : (polyG1 p).coeff 0 = (2 * P0 * P1).coeff 0 := by
        rw [coeff_polyG1, if_pos (Nat.zero_le _), mul_coeff_zero, mul_coeff_zero]
        simp only [P1, clausenP1, coeff_poly_range, if_pos (Nat.zero_le _), g1Coeff, harm1, clausenP1Coeff]
        simp
      have ⟨hG0_eq, hG1_eq⟩ := pfL_pair_unique hp5 (polyG0 p) (polyG1 p) (P0 ^ 2) (2 * P0 * P1)
        (natDegree_polyG0_le p) (natDegree_polyG1_le p) hsq_deg h2_deg
        (pfL0_polyG0 hp5) (pfL_polyG1 hp5) hL0_sq hL1_sq hc0 hc1
      have hP0_one : P0.eval 1 = 0 := by
        have h := hG0_one; rw [hG0_eq, eval_pow] at h; exact eq_zero_of_pow_eq_zero h
      set W2 : Polynomial (ZMod p) := P0 * (theta P1 + C (2 : ZMod p)⁻¹ * P0) - P1 * theta P0
      have hW2_ode : (1 - C 64 * X) * W2.derivative = C 32 * W2 := by
        have h0' : (1 - C 64 * X) * theta (theta P0) = C 32 * X * theta P0 + C 4 * X * P0 := by
          have c1 : (C (64 : ZMod p) * C (2 * a) : Polynomial (ZMod p)) = C 32 := by
            rw [← map_mul]; congr 1; linear_combination 32 * h4inv
          have c2 : (C (64 : ZMod p) * C (a ^ 2) : Polynomial (ZMod p)) = C 4 := by
            rw [← map_mul]; congr 1
            have h16 : (16 : ZMod p) * a ^ 2 = 1 := by
              calc (16 : ZMod p) * a ^ 2 = (4 * a) ^ 2 := by ring
                _ = 1 := by rw [h4inv, one_pow]
            linear_combination 4 * h16
          linear_combination hP0_ode + X * theta P0 * c1 + X * P0 * c2
        have h1' : (1 - C 64 * X) * theta (theta P1) =
            C 32 * X * theta P1 + C 4 * X * P1 - (1 - C 64 * X) * theta P0 + C 16 * X * P0 := by
          have c1 : (C (64 : ZMod p) * C (2 * a) : Polynomial (ZMod p)) = C 32 := by
            rw [← map_mul]; congr 1; linear_combination 32 * h4inv
          have c2 : (C (64 : ZMod p) * C (a ^ 2) : Polynomial (ZMod p)) = C 4 := by
            rw [← map_mul]; congr 1
            have h16 : (16 : ZMod p) * a ^ 2 = 1 := by
              calc (16 : ZMod p) * a ^ 2 = (4 * a) ^ 2 := by ring
                _ = 1 := by rw [h4inv, one_pow]
            linear_combination 4 * h16
          have c3 : (C (64 : ZMod p) * C a : Polynomial (ZMod p)) = C 16 := by
            rw [← map_mul]; congr 1; linear_combination 16 * h4inv
          linear_combination hP1_ode + X * theta P1 * c1 + X * P1 * c2 + X * P0 * c3
        have h2C : (C (2 : ZMod p) * C (2 : ZMod p)⁻¹ : Polynomial (ZMod p)) = 1 := by
          rw [← map_mul, h2inv, map_one]
        have hth : (1 - C 64 * X) * theta W2 = C 32 * X * W2 := by
          simp only [W2, theta_sub, theta_mul, theta_add, theta_C, zero_mul, zero_add]
          simp only [map_ofNat] at h0' h1' h2C ⊢
          linear_combination
            P0 * h1' - P1 * h0' +
            ((1 - 64 * X) * P0 * theta P0 - 16 * X * P0 ^ 2) * h2C
        have hX : X * ((1 - C 64 * X) * W2.derivative - C 32 * W2) = 0 := by
          unfold theta at hth; linear_combination hth
        exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left Polynomial.X_ne_zero)
      set W2_rhs : Polynomial (ZMod p) := C (2 : ZMod p)⁻¹ * (1 - C 64 * X) ^ m
      have hW2_rhs_ode : (1 - C 64 * X) * W2_rhs.derivative = C 32 * W2_rhs := by
        simp only [W2_rhs, derivative_C_mul, derivative_pow, derivative_sub, derivative_one,
          derivative_X, mul_one, zero_sub, mul_neg]
        have hm64 : ((m : ZMod p) * (-64 : ZMod p)) = 32 := by
          have h2m' : ((2 * m + 1 : ℕ) : ZMod p) = 0 := by rw [h2m, ZMod.natCast_self]
          push_cast at h2m' ⊢; linear_combination -32 * h2m'
        have hpow : (1 - C 64 * X : Polynomial (ZMod p)) ^ m =
            (1 - C 64 * X) * (1 - C 64 * X) ^ (m - 1) := by
          conv_lhs => rw [show m = (m - 1) + 1 by omega]
          rw [pow_succ']
        have hC : (C (m : ZMod p) * (-C 64) : Polynomial (ZMod p)) = C 32 := by
          rw [← map_neg, ← map_mul, hm64]
        calc -((1 - C 64 * X) * (C (2 : ZMod p)⁻¹ * (C (m : ZMod p) * (1 - C 64 * X) ^ (m - 1) * C 64)))
            = (C (m : ZMod p) * (-C 64)) * (C (2 : ZMod p)⁻¹ * ((1 - C 64 * X) * (1 - C 64 * X) ^ (m - 1))) := by ring
          _ = C 32 * (C (2 : ZMod p)⁻¹ * (1 - C 64 * X) ^ m) := by rw [hC, ← hpow]
      have hW2_deg : W2.natDegree < p := by
        have ht0 : (theta P0).natDegree ≤ d := (natDegree_theta_le _).trans hP0d
        have ht1 : (theta P1).natDegree ≤ d := (natDegree_theta_le _).trans hP1d
        have h1 : (P0 * (theta P1 + C (2 : ZMod p)⁻¹ * P0)).natDegree ≤ 2 * d :=
          natDegree_mul_le.trans <| (Nat.add_le_add hP0d ((natDegree_add_le _ _).trans
            (max_le ht1 (natDegree_C_mul_le _ _ |>.trans hP0d)))).trans (by omega)
        have h2 : (P1 * theta P0).natDegree ≤ 2 * d :=
          natDegree_mul_le.trans ((Nat.add_le_add hP1d ht0).trans (by omega))
        exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le h1 h2)) (by omega)
      have hW2_rhs_deg : W2_rhs.natDegree < p := by
        have hle : W2_rhs.natDegree ≤ m :=
          (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
            ((Nat.mul_le_mul_left m natDegree_one_sub_C64_X_le).trans (by omega)))
        omega
      have hW2_c0 : W2.coeff 0 = W2_rhs.coeff 0 := by
        simp only [coeff_zero_eq_eval_zero, W2, W2_rhs, eval_sub, eval_mul, eval_add, eval_C,
          eval_pow, eval_one, eval_X, mul_zero, sub_zero, one_pow, mul_one]
        have hth0 : ∀ P : Polynomial (ZMod p), (theta P).eval 0 = 0 := fun P => by unfold theta; simp
        have hP00 : P0.eval 0 = 1 := by
          rw [← coeff_zero_eq_eval_zero]
          simp only [P0, clausenP0, coeff_poly_range, if_pos (Nat.zero_le _), clausenP0Coeff]
        rw [hth0, hth0, hP00]; ring
      have hW2_eq : W2 = W2_rhs :=
        lin_ode_unique 32 W2 W2_rhs hW2_deg hW2_rhs_deg hW2_ode hW2_rhs_ode hW2_c0
      have hW2_one := congrArg (Polynomial.eval 1) hW2_eq
      simp only [W2, W2_rhs, eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_one, eval_X,
        mul_one, hP0_one, zero_mul, zero_sub] at hW2_one
      have h164 : (1 - 64 : ZMod p) = -63 := by norm_num
      rw [h164, hneg63_pow] at hW2_one
      have hprod_one : 2 * (theta P0).eval 1 * P1.eval 1 = 1 := by
        linear_combination -2 * hW2_one + h2inv
      refine ⟨?_, ?_, ?_⟩
      · rw [hG0_eq, sq, theta_mul, eval_add, eval_mul, eval_mul, hP0_one]; ring
      · rw [hG1_eq, eval_mul, eval_mul, hP0_one]; ring
      · rw [hG1_eq, hG0_eq]
        simp only [theta_mul, theta_two, zero_mul, zero_add, eval_add, eval_mul, eval_pow,
          eval_ofNat, hP0_one]
        linear_combination hprod_one
    · -- Case p ≡ 3 (mod 4): a = 3/4, d = (p - 3) / 4
      set d := (p - 3) / 4
      have h4d : 4 * d + 3 = p := by omega
      set a : ZMod p := 3 * (4 : ZMod p)⁻¹
      have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4ne
      have had : a + (d : ZMod p) = 0 := by
        have hp0 : ((4 * d + 3 : ℕ) : ZMod p) = 0 := by rw [h4d, ZMod.natCast_self]
        push_cast at hp0
        apply mul_left_cancel₀ h4ne
        simp only [a]; linear_combination hp0 + 3 * h4inv
      have ha_ne : ∀ k < d, a + (k : ZMod p) ≠ 0 := by
        intro k hk h0
        have h4 : ((4 * k + 3 : ℕ) : ZMod p) = 0 := by
          simp only [a] at h0; push_cast; linear_combination 4 * h0 - 3 * h4inv
        exact zmod_ne_zero_of_pos_lt (by omega) (by omega) h4
      set P0 := clausenP0 p a d
      set P1 := clausenP1 p a d
      have ⟨hP0_ode, hP1_ode⟩ := clausenP_odes hp5 a d (by omega) had ha_ne
      have ⟨hL0_sq, hL1_sq⟩ := clausen_lift_three_quarters hp5 P0 P1 hP0_ode hP1_ode
      have hP0d : P0.natDegree ≤ d :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          simp only [P0, clausenP0, coeff_poly_range]; exact if_neg (by omega)
      have hP1d : P1.natDegree ≤ d :=
        Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => by
          simp only [P1, clausenP1, coeff_poly_range]; exact if_neg (by omega)
      have h164_deg : (1 - C 64 * X : Polynomial (ZMod p)).natDegree ≤ 1 :=
        natDegree_one_sub_C64_X_le
      have hsq_deg : ((1 - C 64 * X) * P0 ^ 2).natDegree ≤ m := by
        rw [sq]; exact natDegree_mul_le.trans <| (Nat.add_le_add h164_deg
          (natDegree_mul_le.trans (Nat.add_le_add hP0d hP0d))).trans (by omega)
      have h2_deg : (2 * (1 - C 64 * X) * P0 * P1).natDegree ≤ m := by
        have h2d : (2 : Polynomial (ZMod p)).natDegree = 0 := by simp
        have h21 : (2 * (1 - C 64 * X : Polynomial (ZMod p))).natDegree ≤ 1 :=
          natDegree_mul_le.trans (by omega)
        have h210 : (2 * (1 - C 64 * X) * P0).natDegree ≤ 1 + d :=
          natDegree_mul_le.trans (Nat.add_le_add h21 hP0d)
        exact natDegree_mul_le.trans ((Nat.add_le_add h210 hP1d).trans (by omega))
      have hc0 : (polyG0 p).coeff 0 = ((1 - C 64 * X) * P0 ^ 2).coeff 0 := by
        rw [coeff_polyG0, if_pos (Nat.zero_le _), sq, mul_coeff_zero, mul_coeff_zero]
        simp only [P0, clausenP0, coeff_poly_range, if_pos (Nat.zero_le _), g0Coeff, clausenP0Coeff]
        simp
      have hc1 : (polyG1 p).coeff 0 = (2 * (1 - C 64 * X) * P0 * P1).coeff 0 := by
        rw [coeff_polyG1, if_pos (Nat.zero_le _), mul_coeff_zero, mul_coeff_zero, mul_coeff_zero]
        simp only [P1, clausenP1, coeff_poly_range, if_pos (Nat.zero_le _), g1Coeff, harm1, clausenP1Coeff]
        simp
      have ⟨hG0_eq, hG1_eq⟩ := pfL_pair_unique hp5 (polyG0 p) (polyG1 p)
        ((1 - C 64 * X) * P0 ^ 2) (2 * (1 - C 64 * X) * P0 * P1)
        (natDegree_polyG0_le p) (natDegree_polyG1_le p) hsq_deg h2_deg
        (pfL0_polyG0 hp5) (pfL_polyG1 hp5) hL0_sq hL1_sq hc0 hc1
      have hP0_one : P0.eval 1 = 0 := by
        have h := hG0_one
        rw [hG0_eq, eval_mul, eval_sub, eval_one, eval_mul, eval_C, eval_X, mul_one, eval_pow] at h
        have h164 : (1 - 64 : ZMod p) = -63 := by norm_num
        rw [h164] at h
        exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp h).resolve_left hneg63_ne)
      set W2 : Polynomial (ZMod p) := P0 * (theta P1 + C (2 : ZMod p)⁻¹ * P0) - P1 * theta P0
      have hW2_ode : (1 - C 64 * X) * W2.derivative = C 96 * W2 := by
        have h0' : (1 - C 64 * X) * theta (theta P0) = C 96 * X * theta P0 + C 36 * X * P0 := by
          have c1 : (C (64 : ZMod p) * C (2 * a) : Polynomial (ZMod p)) = C 96 := by
            rw [← map_mul]; congr 1; simp only [a]; linear_combination 96 * h4inv
          have c2 : (C (64 : ZMod p) * C (a ^ 2) : Polynomial (ZMod p)) = C 36 := by
            rw [← map_mul]; congr 1; simp only [a]
            have h16 : (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = 1 := by
              calc (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = (4 * (4 : ZMod p)⁻¹) ^ 2 := by ring
                _ = 1 := by rw [h4inv, one_pow]
            linear_combination 36 * h16
          linear_combination hP0_ode + X * theta P0 * c1 + X * P0 * c2
        have h1' : (1 - C 64 * X) * theta (theta P1) =
            C 96 * X * theta P1 + C 36 * X * P1 - (1 - C 64 * X) * theta P0 + C 48 * X * P0 := by
          have c1 : (C (64 : ZMod p) * C (2 * a) : Polynomial (ZMod p)) = C 96 := by
            rw [← map_mul]; congr 1; simp only [a]; linear_combination 96 * h4inv
          have c2 : (C (64 : ZMod p) * C (a ^ 2) : Polynomial (ZMod p)) = C 36 := by
            rw [← map_mul]; congr 1; simp only [a]
            have h16 : (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = 1 := by
              calc (16 : ZMod p) * (4 : ZMod p)⁻¹ ^ 2 = (4 * (4 : ZMod p)⁻¹) ^ 2 := by ring
                _ = 1 := by rw [h4inv, one_pow]
            linear_combination 36 * h16
          have c3 : (C (64 : ZMod p) * C a : Polynomial (ZMod p)) = C 48 := by
            rw [← map_mul]; congr 1; simp only [a]; linear_combination 48 * h4inv
          linear_combination hP1_ode + X * theta P1 * c1 + X * P1 * c2 + X * P0 * c3
        have h2C : (C (2 : ZMod p) * C (2 : ZMod p)⁻¹ : Polynomial (ZMod p)) = 1 := by
          rw [← map_mul, h2inv, map_one]
        have hth : (1 - C 64 * X) * theta W2 = C 96 * X * W2 := by
          simp only [W2, theta_sub, theta_mul, theta_add, theta_C, zero_mul, zero_add]
          simp only [map_ofNat] at h0' h1' h2C ⊢
          linear_combination
            P0 * h1' - P1 * h0' +
            ((1 - 64 * X) * P0 * theta P0 - 48 * X * P0 ^ 2) * h2C
        have hX : X * ((1 - C 64 * X) * W2.derivative - C 96 * W2) = 0 := by
          unfold theta at hth; linear_combination hth
        exact sub_eq_zero.mp ((mul_eq_zero.mp hX).resolve_left Polynomial.X_ne_zero)
      set W2_rhs : Polynomial (ZMod p) := C (2 : ZMod p)⁻¹ * (1 - C 64 * X) ^ (m - 1)
      have hW2_rhs_ode : (1 - C 64 * X) * W2_rhs.derivative = C 96 * W2_rhs := by
        simp only [W2_rhs, derivative_C_mul, derivative_pow, derivative_sub, derivative_one,
          derivative_X, mul_one, zero_sub, mul_neg]
        have hm64 : (((m - 1 : ℕ) : ZMod p) * (-64 : ZMod p)) = 96 := by
          have h2m' : ((2 * (m - 1) + 3 : ℕ) : ZMod p) = 0 := by
            rw [show 2 * (m - 1) + 3 = p by omega, ZMod.natCast_self]
          push_cast at h2m' ⊢; linear_combination -32 * h2m'
        have hpow : (1 - C 64 * X : Polynomial (ZMod p)) ^ (m - 1) =
            (1 - C 64 * X) * (1 - C 64 * X) ^ (m - 2) := by
          conv_lhs => rw [show m - 1 = (m - 2) + 1 by omega]
          rw [pow_succ']
        have hC : (C ((m - 1 : ℕ) : ZMod p) * (-C 64) : Polynomial (ZMod p)) = C 96 := by
          rw [← map_neg, ← map_mul, hm64]
        rw [show m - 1 - 1 = m - 2 by omega]
        calc -((1 - C 64 * X) * (C (2 : ZMod p)⁻¹ * (C ((m - 1 : ℕ) : ZMod p) * (1 - C 64 * X) ^ (m - 2) * C 64)))
            = (C ((m - 1 : ℕ) : ZMod p) * (-C 64)) *
                (C (2 : ZMod p)⁻¹ * ((1 - C 64 * X) * (1 - C 64 * X) ^ (m - 2))) := by ring
          _ = C 96 * (C (2 : ZMod p)⁻¹ * (1 - C 64 * X) ^ (m - 1)) := by rw [hC, ← hpow]
      have hW2_deg : W2.natDegree < p := by
        have ht0 : (theta P0).natDegree ≤ d := (natDegree_theta_le _).trans hP0d
        have ht1 : (theta P1).natDegree ≤ d := (natDegree_theta_le _).trans hP1d
        have h1 : (P0 * (theta P1 + C (2 : ZMod p)⁻¹ * P0)).natDegree ≤ 2 * d :=
          natDegree_mul_le.trans <| (Nat.add_le_add hP0d ((natDegree_add_le _ _).trans
            (max_le ht1 (natDegree_C_mul_le _ _ |>.trans hP0d)))).trans (by omega)
        have h2 : (P1 * theta P0).natDegree ≤ 2 * d :=
          natDegree_mul_le.trans ((Nat.add_le_add hP1d ht0).trans (by omega))
        exact lt_of_le_of_lt ((natDegree_sub_le _ _).trans (max_le h1 h2)) (by omega)
      have hW2_rhs_deg : W2_rhs.natDegree < p := by
        have hle : W2_rhs.natDegree ≤ m - 1 :=
          (natDegree_C_mul_le _ _).trans (natDegree_pow_le.trans
            ((Nat.mul_le_mul_left (m - 1) natDegree_one_sub_C64_X_le).trans (by omega)))
        omega
      have hW2_c0 : W2.coeff 0 = W2_rhs.coeff 0 := by
        simp only [coeff_zero_eq_eval_zero, W2, W2_rhs, eval_sub, eval_mul, eval_add, eval_C,
          eval_pow, eval_one, eval_X, mul_zero, sub_zero, one_pow, mul_one]
        have hth0 : ∀ P : Polynomial (ZMod p), (theta P).eval 0 = 0 := fun P => by unfold theta; simp
        have hP00 : P0.eval 0 = 1 := by
          rw [← coeff_zero_eq_eval_zero]
          simp only [P0, clausenP0, coeff_poly_range, if_pos (Nat.zero_le _), clausenP0Coeff]
        rw [hth0, hth0, hP00]; ring
      have hW2_eq : W2 = W2_rhs :=
        lin_ode_unique 96 W2 W2_rhs hW2_deg hW2_rhs_deg hW2_ode hW2_rhs_ode hW2_c0
      have hW2_one := congrArg (Polynomial.eval 1) hW2_eq
      simp only [W2, W2_rhs, eval_sub, eval_mul, eval_add, eval_C, eval_pow, eval_one, eval_X,
        mul_one, hP0_one, zero_mul, zero_sub] at hW2_one
      have h164 : (1 - 64 : ZMod p) = -63 := by norm_num
      rw [h164] at hW2_one
      have hpow_m : (-63 : ZMod p) * (-63 : ZMod p) ^ (m - 1) = -1 := by
        rw [← pow_succ', show m - 1 + 1 = m by omega, hneg63_pow]
      have hprod_one : 2 * (-63 : ZMod p) * (theta P0).eval 1 * P1.eval 1 = 1 := by
        linear_combination -2 * (-63 : ZMod p) * hW2_one - (2 : ZMod p) * (2 : ZMod p)⁻¹ * hpow_m + h2inv
      refine ⟨?_, ?_, ?_⟩
      · simp only [hG0_eq, sq, theta_mul, eval_add, eval_mul, hP0_one]; ring
      · rw [hG1_eq, eval_mul, eval_mul, eval_mul, hP0_one]; ring
      · rw [hG1_eq, hG0_eq]
        simp only [theta_mul, theta_two, zero_mul, zero_add, eval_add, eval_mul, eval_sub,
          eval_one, eval_C, eval_X, eval_pow, eval_ofNat, mul_one, hP0_one, h164]
        linear_combination hprod_one
  obtain ⟨hS1_e, hG1_one, hr11_one⟩ := h_three
  have hS1 : halfS1 p = 0 := by rwa [← eval_one_theta_polyG0]
  have hT1 : halfT1 p = 0 := by
    rw [eval_one_polyG1] at hG1_one
    exact (mul_eq_zero.mp hG1_one).resolve_left h6ne
  -- Plug into W3(1) = -1!
  have hW3_eval : (wronskian3 p).eval 1 = -(halfS2 p * halfCr p) := by
    unfold wronskian3
    simp only [eval_add, eval_sub, eval_mul, hG0_one, hS1_e, hG1_one, hr11_one,
      eval_one_theta2_polyG0, eval_one_polyG2]
    ring
  have hS2Cr : halfS2 p * halfCr p = 1 := by
    linear_combination -(hW3_eval.symm.trans hW3_one)
  exact ⟨hS1, hT1, hS2Cr⟩

end Bala79727


