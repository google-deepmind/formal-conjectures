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
public import FormalConjecturesForMathlib.NumberTheory.Oeis79727Conj4.HalfSumModP2

@[expose] public section

open scoped BigOperators
open Polynomial

namespace Oeis79727Conj4

/-- Harmonic sum $H_r = \sum_{j=1}^r j^{-1}$ in `ZMod m`. -/
def harm1 (m r : ℕ) : ZMod m :=
  ∑ j ∈ Finset.Icc 1 r, (j : ZMod m)⁻¹

/-- Harmonic-weighted half-block sum $\sum_{r=0}^{(p-1)/2} \binom{2r}{r}^3 (H_{2r} - H_r)$ in `ZMod p`. -/
def halfT1 (p : ℕ) : ZMod p :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
    ((2 * r).choose r : ZMod p) ^ 3 * (harm1 p (2 * r) - harm1 p r)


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



/-! ### Part 2: The polynomials $G_0, G_1 \in \mathbb{F}_p[X]$ and their 3rd-order ODEs -/


def g0Coeff (p r : ℕ) : ZMod p :=
  ((Nat.choose (2 * r) r : ZMod p) ^ 3)

def g1Coeff (p r : ℕ) : ZMod p :=
  g0Coeff p r * (6 * (harm1 p (2 * r) - harm1 p r))


noncomputable def polyG0 (p : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1), C (g0Coeff p r) * X ^ r

noncomputable def polyG1 (p : ℕ) : Polynomial (ZMod p) :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1), C (g1Coeff p r) * X ^ r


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


lemma natDegree_polyG0_le (p : ℕ) : (polyG0 p).natDegree ≤ (p - 1) / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyG0, if_neg (by omega)]

lemma natDegree_polyG1_le (p : ℕ) : (polyG1 p).natDegree ≤ (p - 1) / 2 := by
  refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  rw [coeff_polyG1, if_neg (by omega)]


lemma eval_one_polyG0 (p : ℕ) : (polyG0 p).eval 1 = (halfS0 p : ZMod p) := by
  unfold polyG0 halfS0 g0Coeff
  simp [eval_finsetSum]


lemma eval_one_polyG1 (p : ℕ) : (polyG1 p).eval 1 = 6 * halfT1 p := by
  unfold polyG1 halfT1 g1Coeff g0Coeff
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_X, one_pow, mul_one,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ => by ring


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



/-! ### Part 3: Exact 3rd-order Picard-Fuchs ODEs for $(G_0, G_1)$ -/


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


private lemma natDegree_one_sub_C64_X_le {p : ℕ} :
    (1 - C (64 : ZMod p) * X).natDegree ≤ 1 := by
  refine (natDegree_sub_le _ _).trans (max_le (by simp) ?_)
  exact (natDegree_C_mul_le _ _).trans natDegree_X_le



/-! ### Part 4: Clausen $t$-deformation ($p \equiv 1, 3 \pmod 4$) and vanishing of `halfT1` -/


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


/-- **Harmonic Half-Block Vanishing Theorem:**
For any prime $p \ge 5$ with $p \neq 7$ and $S_0(p) \equiv 0 \pmod p$, we have `halfT1 p = 0`
in `ZMod p`. -/
theorem halfT1_eq_zero_of_halfS0_zero {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p) (hp7 : p ≠ 7)
    (hS0 : (halfS0 p : ZMod p) = 0) :
    halfT1 p = 0 := by
  have hp : p.Prime := Fact.out
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := two_ne_zero_zmod hp5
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
  have hG0_one : (polyG0 p).eval 1 = 0 := by rw [eval_one_polyG0, hS0]
  have hG1_one : (polyG1 p).eval 1 = 0 := by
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
        simp only [P0, P1, clausenP0, clausenP1, coeff_poly_range, if_pos (Nat.zero_le _),
          g1Coeff, harm1, clausenP0Coeff, clausenP1Coeff]
        simp
      have ⟨hG0_eq, hG1_eq⟩ := pfL_pair_unique hp5 (polyG0 p) (polyG1 p) (P0 ^ 2) (2 * P0 * P1)
        (natDegree_polyG0_le p) (natDegree_polyG1_le p) hsq_deg h2_deg
        (pfL0_polyG0 hp5) (pfL_polyG1 hp5) hL0_sq hL1_sq hc0 hc1
      have hP0_one : P0.eval 1 = 0 := by
        have h := hG0_one
        rw [hG0_eq, eval_pow] at h
        exact eq_zero_of_pow_eq_zero h
      rw [hG1_eq, eval_mul, eval_mul, hP0_one]; ring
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
      rw [hG1_eq, eval_mul, eval_mul, eval_mul, hP0_one]; ring
  rw [eval_one_polyG1] at hG1_one
  exact (mul_eq_zero.mp hG1_one).resolve_left h6ne

end Oeis79727Conj4
