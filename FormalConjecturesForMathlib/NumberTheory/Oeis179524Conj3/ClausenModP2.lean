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

public import FormalConjecturesForMathlib.NumberTheory.Oeis179524Conj3.CombModP2
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.FieldTheory.Finite.Basic

/-!
# Clausen and Euler-Clausen square lift modulo $p^2$

Working directly over `Polynomial (ZMod (p ^ 2))`, this file proves that the truncated
hypergeometric sum from `CombModP2.sum_a179524_zmod_sq` equals $e(-1/4) \cdot G(-1/4)^2$
in $\mathbb{Z}/p^2\mathbb{Z}$, where $e(z) = 1$ for $p \equiv 1, 3 \pmod 8$ and $e(z) = 1 - z$
for $p \equiv 5, 7 \pmod 8$, and $G$ is a truncated ${}_2F_1$ polynomial whose coefficients of
degree $> \lfloor p/8 \rfloor$ are divisible by $p$ and whose coefficients of degree
$> 3\lfloor p/8 \rfloor + r$ vanish modulo $p^2$.

Consequently, vanishing of $G(-1/4) \pmod p$ immediately implies
$\sum_{k=0}^{p-1} a(k) \equiv 0 \pmod{p^2}$.
-/

@[expose] public section

namespace Oeis179524Conj3

open Polynomial Finset

/-! ### Part 1: Generic 2nd-order and 3rd-order hypergeometric ODE operators -/

/-- Second-order hypergeometric operator
$L_2(a, b, c; F) = X(1 - X) F'' + (c - (a + b + 1) X) F' - a b F$. -/
noncomputable def hypOp2 {R : Type*} [CommRing R] (a b c : R) (F : Polynomial R) : Polynomial R :=
  X * (1 - X) * derivative (derivative F) +
    (C c - C (a + b + 1) * X) * derivative F - C (a * b) * F

/-- Third-order Clausen hypergeometric operator
$L_3(\alpha, \beta, \gamma, \delta, \epsilon; W)$. -/
noncomputable def hypOp3 {R : Type*} [CommRing R] (al be ga de ep : R) (W : Polynomial R) :
    Polynomial R :=
  X ^ 2 * (1 - X) * derivative (derivative (derivative W)) +
    X * (C (de + ep + 1) - C (al + be + ga + 3) * X) * derivative (derivative W) +
    (C (de * ep) - C (al * be + be * ga + ga * al + al + be + ga + 1) * X) * derivative W -
    C (al * be * ga) * W

private lemma coeff_X_mul {R : Type*} [CommRing R] (P : Polynomial R) (k : ℕ) :
    (X * P).coeff k = if k = 0 then 0 else P.coeff (k - 1) := by
  cases k with
  | zero => simp
  | succ k => simp

private lemma coeff_X_sq_mul {R : Type*} [CommRing R] (P : Polynomial R) (k : ℕ) :
    (X ^ 2 * P).coeff k = if k < 2 then 0 else P.coeff (k - 2) := by
  rcases k with _ | _ | k
  · simp [sq]
  · simp [sq, mul_assoc]
  · simp [sq, mul_assoc]

private lemma coeff_X_cube_mul {R : Type*} [CommRing R] (P : Polynomial R) (k : ℕ) :
    (X ^ 3 * P).coeff k = if k < 3 then 0 else P.coeff (k - 3) := by
  rcases k with _ | _ | _ | k
  · simp [pow_succ, mul_assoc]
  · simp [pow_succ, mul_assoc]
  · simp [pow_succ, mul_assoc]
  · simp [pow_succ, mul_assoc]

/-- Coefficient formula for $L_2(a, b, c; F)$:
$[X^k] L_2(a, b, c; F) = (k + 1)(c + k) F_{k+1} - (a + k)(b + k) F_k$. -/
lemma coeff_hypOp2 {R : Type*} [CommRing R] (a b c : R) (F : Polynomial R) (k : ℕ) :
    (hypOp2 a b c F).coeff k =
      ((k : R) + 1) * (c + (k : R)) * F.coeff (k + 1) -
        (a + (k : R)) * (b + (k : R)) * F.coeff k := by
  have hrew : hypOp2 a b c F =
      X * derivative (derivative F) - X ^ 2 * derivative (derivative F) +
      C c * derivative F - C (a + b + 1) * (X * derivative F) - C (a * b) * F := by
    unfold hypOp2; ring
  rw [hrew]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_sq_mul, coeff_derivative]
  rcases k with _ | _ | k
  · simp
  · simp; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ (k + 2 < 2) by omega,
      show k + 2 - 1 = k + 1 by omega]
    push_cast
    ring

/-- Coefficient formula for $L_3(\alpha, \beta, \gamma, \delta, \epsilon; W)$:
$[X^k] L_3(W) = (k + 1)(\delta + k)(\epsilon + k) W_{k+1} - (\alpha + k)(\beta + k)(\gamma + k) W_k$. -/
lemma coeff_hypOp3 {R : Type*} [CommRing R] (al be ga de ep : R) (W : Polynomial R) (k : ℕ) :
    (hypOp3 al be ga de ep W).coeff k =
      ((k : R) + 1) * (de + (k : R)) * (ep + (k : R)) * W.coeff (k + 1) -
        (al + (k : R)) * (be + (k : R)) * (ga + (k : R)) * W.coeff k := by
  have hrew : hypOp3 al be ga de ep W =
      X ^ 2 * derivative (derivative (derivative W)) -
      X ^ 3 * derivative (derivative (derivative W)) +
      C (de + ep + 1) * (X * derivative (derivative W)) -
      C (al + be + ga + 3) * (X ^ 2 * derivative (derivative W)) +
      C (de * ep) * derivative W -
      C (al * be + be * ga + ga * al + al + be + ga + 1) * (X * derivative W) -
      C (al * be * ga) * W := by
    unfold hypOp3; ring
  rw [hrew]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_X_sq_mul, coeff_X_cube_mul,
    coeff_derivative]
  rcases k with _ | _ | _ | k
  · simp
  · simp; ring
  · simp; ring
  · simp only [Nat.succ_ne_zero, ↓reduceIte, show ¬ (k + 3 < 2) by omega,
      show ¬ (k + 3 < 3) by omega,
      show k + 3 - 1 = k + 2 by omega, show k + 3 - 2 = k + 1 by omega]
    push_cast
    ring

/-- Exact Clausen differential identity over any commutative ring $R$ where $2 c = 2 a + 2 b + 1$. -/
lemma hypOp3_sq_eq {R : Type*} [CommRing R] (a b c : R) (hc : 2 * c = 2 * a + 2 * b + 1)
    (F : Polynomial R) :
    hypOp3 (2 * a) (2 * b) (a + b) c (2 * a + 2 * b) (F ^ 2) =
      2 * X * F * derivative (hypOp2 a b c F) +
        (6 * X * derivative F + C (4 * a + 4 * b) * F) * hypOp2 a b c F := by
  have hcC : 2 * C c = 2 * C a + 2 * C b + 1 := by
    have h := congrArg C hc
    simpa [map_add, map_mul, map_ofNat, map_one] using h
  have hd1 : derivative (F ^ 2) = 2 * F * derivative F := by
    rw [derivative_pow]; simp [map_ofNat]
  have hd2 : derivative (derivative (F ^ 2)) =
      2 * (derivative F) ^ 2 + 2 * F * derivative (derivative F) := by
    rw [hd1, derivative_mul, derivative_mul]; simp; ring
  have hd3 : derivative (derivative (derivative (F ^ 2))) =
      6 * derivative F * derivative (derivative F) + 2 * F * derivative (derivative (derivative F)) := by
    rw [hd2, derivative_add, derivative_mul, derivative_pow, derivative_mul, derivative_mul]
    simp [map_ofNat]; ring
  have hL2d : derivative (hypOp2 a b c F) =
      (1 - 2 * X) * derivative (derivative F) +
      X * (1 - X) * derivative (derivative (derivative F)) -
      C (a + b + 1) * derivative F +
      (C c - C (a + b + 1) * X) * derivative (derivative F) -
      C (a * b) * derivative F := by
    unfold hypOp2
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X,
      derivative_one, zero_mul, zero_add, one_mul, mul_one, zero_sub, mul_neg]
    ring
  unfold hypOp3
  rw [hd3, hd2, hd1, hL2d]
  unfold hypOp2
  simp only [map_add, map_mul, map_ofNat, map_one]
  linear_combination (-2 * X * (derivative F) ^ 2) * hcC

/-- Exact Euler-Clausen differential identity over any commutative ring $R$ where
$2 c = 2 a + 2 b + 1$. -/
lemma hypOp3_one_sub_X_mul_sq_eq {R : Type*} [CommRing R] (a b c : R)
    (hc : 2 * c = 2 * a + 2 * b + 1) (G : Polynomial R) :
    hypOp3 (2 * a) (2 * b) (a + b) c (2 * a + 2 * b) ((1 - X) * G ^ 2) =
      2 * X * (1 - X) * G * derivative (hypOp2 (c - a) (c - b) c G) +
        (6 * X * (1 - X) * derivative G +
          (C (4 * a + 4 * b) * (1 - X) - 4 * X) * G) * hypOp2 (c - a) (c - b) c G := by
  have hcC : 2 * C c = 2 * C a + 2 * C b + 1 := by
    have h := congrArg C hc
    simpa [map_add, map_mul, map_ofNat, map_one] using h
  have hd1 : derivative ((1 - X) * G ^ 2) = -(G ^ 2) + 2 * (1 - X) * G * derivative G := by
    rw [derivative_mul, derivative_sub, derivative_one, derivative_X, derivative_pow]
    simp [map_ofNat]; ring
  have hd2 : derivative (derivative ((1 - X) * G ^ 2)) =
      -4 * G * derivative G + 2 * (1 - X) * ((derivative G) ^ 2 + G * derivative (derivative G)) := by
    rw [hd1, derivative_add, derivative_neg, derivative_pow, derivative_mul, derivative_mul,
      derivative_mul, derivative_sub, derivative_one, derivative_X]
    simp [map_ofNat]; ring
  have hd3 : derivative (derivative (derivative ((1 - X) * G ^ 2))) =
      -6 * (derivative G) ^ 2 - 6 * G * derivative (derivative G) +
      2 * (1 - X) * (3 * derivative G * derivative (derivative G) +
        G * derivative (derivative (derivative G))) := by
    rw [hd2, derivative_add, derivative_mul, derivative_mul, derivative_mul, derivative_mul,
      derivative_add, derivative_pow, derivative_mul, derivative_sub, derivative_one, derivative_X]
    simp [map_ofNat]; ring
  have hL2d : derivative (hypOp2 (c - a) (c - b) c G) =
      (1 - 2 * X) * derivative (derivative G) +
      X * (1 - X) * derivative (derivative (derivative G)) -
      C ((c - a) + (c - b) + 1) * derivative G +
      (C c - C ((c - a) + (c - b) + 1) * X) * derivative (derivative G) -
      C ((c - a) * (c - b)) * derivative G := by
    unfold hypOp2
    simp only [derivative_sub, derivative_add, derivative_mul, derivative_C, derivative_X,
      derivative_one, zero_mul, zero_add, one_mul, mul_one, zero_sub, mul_neg]
    ring
  unfold hypOp3
  rw [hd3, hd2, hd1, hL2d]
  unfold hypOp2
  simp only [map_add, map_sub, map_mul, map_ofNat, map_one]
  linear_combination
    (-2 * X * (derivative G) ^ 2 + 4 * X * G * derivative G - X * G ^ 2 +
      8 * X ^ 2 * (derivative G) ^ 2 + 2 * X ^ 2 * G * derivative (derivative G) -
      8 * X ^ 2 * G * derivative G - 6 * X ^ 3 * (derivative G) ^ 2 -
      2 * X ^ 3 * G * derivative (derivative G) + 4 * C c * X * G * derivative G -
      2 * C c * X * G ^ 2 - 4 * C c * X ^ 2 * G * derivative G +
      4 * C b * X * G * derivative G - C b * X * G ^ 2 - 4 * C b * X ^ 2 * G * derivative G +
      2 * C b * C c * G ^ 2 - 2 * C b * C c * X * G ^ 2 +
      4 * C a * X * G * derivative G - C a * X * G ^ 2 - 4 * C a * X ^ 2 * G * derivative G +
      2 * C a * C c * G ^ 2 - 2 * C a * C c * X * G ^ 2) * hcC

/-! ### Part 2: Vanishing of coefficients $< h$ under `hypOp2` $\implies$ `hypOp3` -/

private lemma coeff_mul_eq_zero_of_lt {R : Type*} [CommRing R] {P Q : Polynomial R} {h : ℕ}
    (hP : ∀ k < h, P.coeff k = 0) {k : ℕ} (hk : k < h) :
    (Q * P).coeff k = 0 := by
  rw [coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hx2 : x.2 < h := by
    have := Finset.mem_antidiagonal.mp hx
    omega
  rw [hP x.2 hx2, mul_zero]

private lemma coeff_X_mul_derivative_eq_zero_of_lt {R : Type*} [CommRing R] {P Q : Polynomial R}
    {h : ℕ} (hP : ∀ k < h, P.coeff k = 0) {k : ℕ} (hk : k < h) :
    (X * Q * derivative P).coeff k = 0 := by
  rw [mul_assoc, coeff_X_mul]
  cases k with
  | zero => simp
  | succ k =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    apply coeff_mul_eq_zero_of_lt (h := h - 1)
    · intro j hj
      rw [coeff_derivative, hP (j + 1) (by omega), zero_mul]
    · omega

/-! ### Part 3: The truncated ${}_2F_1$ polynomial in `Polynomial (ZMod (p ^ 2))` -/

/-- Truncated ${}_2F_1(a, b; 1 - p/2; X)$ polynomial up to degree $h = p / 2$ in
`Polynomial (ZMod (p ^ 2))`. -/
noncomputable def hypPoly2 (p : ℕ) (a b : ZMod (p ^ 2)) : Polynomial (ZMod (p ^ 2)) :=
  ∑ k ∈ Finset.range (p / 2 + 1),
    C (poch a k * poch b k *
      ((k.factorial : ZMod (p ^ 2)) *
        poch (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) k)⁻¹) * X ^ k

lemma coeff_hypPoly2 (p : ℕ) (a b : ZMod (p ^ 2)) (k : ℕ) :
    (hypPoly2 p a b).coeff k =
      if k ≤ p / 2 then
        poch a k * poch b k *
          ((k.factorial : ZMod (p ^ 2)) *
            poch (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) k)⁻¹
      else 0 := by
  unfold hypPoly2
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (p / 2 + 1),
      (C (poch a j * poch b j *
        ((j.factorial : ZMod (p ^ 2)) *
          poch (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) j)⁻¹) * X ^ j).coeff k =
      if j = k then
        poch a k * poch b k *
          ((k.factorial : ZMod (p ^ 2)) *
            poch (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) k)⁻¹
      else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k ≠ j := Ne.symm hjk
      simp [hjk, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkh : k ≤ p / 2
  · rw [Finset.sum_ite_eq' (Finset.range (p / 2 + 1)) k]
    simp [Finset.mem_range, hkh]
  · rw [Finset.sum_ite_eq' (Finset.range (p / 2 + 1)) k]
    simp [Finset.mem_range, hkh]

lemma coeff_hypPoly2_zero (p : ℕ) (a b : ZMod (p ^ 2)) :
    (hypPoly2 p a b).coeff 0 = 1 := by
  rw [coeff_hypPoly2]
  simp [poch]

lemma coeff_hypOp2_hypPoly2_eq_zero (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (a b : ZMod (p ^ 2)) {k : ℕ} (hk : k < p / 2) :
    (hypOp2 a b (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) (hypPoly2 p a b)).coeff k = 0 := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  set c : ZMod (p ^ 2) := 1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹
  rw [coeff_hypOp2, coeff_hypPoly2, coeff_hypPoly2]
  simp only [show k + 1 ≤ p / 2 by omega, show k ≤ p / 2 by omega, ↓reduceIte]
  have hu_k : IsUnit ((k.factorial : ZMod (p ^ 2)) * poch c k) :=
    (isUnit_factorial_zmod_sq hp (by omega)).mul (isUnit_poch_one_sub_half_p hp hp2 (by omega))
  have hu_k1 : IsUnit (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1)) :=
    (isUnit_factorial_zmod_sq hp (by omega)).mul (isUnit_poch_one_sub_half_p hp hp2 (by omega))
  have hinv_k := ZMod.mul_inv_of_unit _ hu_k
  have hinv_k1 := ZMod.mul_inv_of_unit _ hu_k1
  have hfac : ((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1) =
      (((k : ZMod (p ^ 2)) + 1) * (c + (k : ZMod (p ^ 2)))) * ((k.factorial : ZMod (p ^ 2)) * poch c k) := by
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, poch_succ]
    ring
  -- Show (((k+1)*(c+k)) * ((k+1)! * poch c (k+1))⁻¹) = (k! * poch c k)⁻¹
  have hinv_rel : ((k : ZMod (p ^ 2)) + 1) * (c + (k : ZMod (p ^ 2))) *
      (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1))⁻¹ =
      ((k.factorial : ZMod (p ^ 2)) * poch c k)⁻¹ := by
    apply hu_k.mul_left_cancel
    calc ((k.factorial : ZMod (p ^ 2)) * poch c k) *
          (((k : ZMod (p ^ 2)) + 1) * (c + (k : ZMod (p ^ 2))) *
            (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1))⁻¹)
        = ((((k : ZMod (p ^ 2)) + 1) * (c + (k : ZMod (p ^ 2)))) *
            ((k.factorial : ZMod (p ^ 2)) * poch c k)) *
          (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1))⁻¹ := by ring
      _ = (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1)) *
          (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1))⁻¹ := by rw [← hfac]
      _ = 1 := hinv_k1
      _ = ((k.factorial : ZMod (p ^ 2)) * poch c k) *
          ((k.factorial : ZMod (p ^ 2)) * poch c k)⁻¹ := hinv_k.symm
  rw [poch_succ, poch_succ]
  calc ((k : ZMod (p ^ 2)) + 1) * (c + (k : ZMod (p ^ 2))) *
        (poch a k * (a + (k : ZMod (p ^ 2))) * (poch b k * (b + (k : ZMod (p ^ 2)))) *
          (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1))⁻¹) -
      (a + (k : ZMod (p ^ 2))) * (b + (k : ZMod (p ^ 2))) *
        (poch a k * poch b k * ((k.factorial : ZMod (p ^ 2)) * poch c k)⁻¹)
      = (a + (k : ZMod (p ^ 2))) * (b + (k : ZMod (p ^ 2))) * poch a k * poch b k *
        (((k : ZMod (p ^ 2)) + 1) * (c + (k : ZMod (p ^ 2))) *
          (((k + 1).factorial : ZMod (p ^ 2)) * poch c (k + 1))⁻¹) -
        (a + (k : ZMod (p ^ 2))) * (b + (k : ZMod (p ^ 2))) * poch a k * poch b k *
        ((k.factorial : ZMod (p ^ 2)) * poch c k)⁻¹ := by ring
    _ = 0 := by rw [hinv_rel, sub_self]

/-- Uniqueness of solution to `hypOp3 = 0` for coefficients $0 \le m \le p / 2$ in `ZMod (p ^ 2)`. -/
lemma coeff_eq_target_of_hypOp3 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (al be ga : ZMod (p ^ 2)) (W : Polynomial (ZMod (p ^ 2)))
    (hW0 : W.coeff 0 = 1)
    (hL3 : ∀ k < p / 2,
      (hypOp3 al be ga (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹)
        (1 - (p : ZMod (p ^ 2))) W).coeff k = 0) :
    ∀ m ≤ p / 2,
      W.coeff m =
        poch al m * poch be m * poch ga m *
          ((m.factorial : ZMod (p ^ 2)) *
            poch (1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹) m *
            poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ := by
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  set de : ZMod (p ^ 2) := 1 - (p : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2))⁻¹
  set ep : ZMod (p ^ 2) := 1 - (p : ZMod (p ^ 2))
  intro m hm
  induction m with
  | zero =>
    simpa [poch] using hW0
  | succ k ih =>
    have hih := ih (by omega)
    have hzero := hL3 k (by omega)
    rw [coeff_hypOp3] at hzero
    have hrec : ((k : ZMod (p ^ 2)) + 1) * (de + (k : ZMod (p ^ 2))) * (ep + (k : ZMod (p ^ 2))) *
        W.coeff (k + 1) =
        (al + (k : ZMod (p ^ 2))) * (be + (k : ZMod (p ^ 2))) * (ga + (k : ZMod (p ^ 2))) *
        W.coeff k := sub_eq_zero.mp hzero
    have hu_step : IsUnit (((k : ZMod (p ^ 2)) + 1) * (de + (k : ZMod (p ^ 2))) * (ep + (k : ZMod (p ^ 2)))) := by
      have hu1 : IsUnit ((k : ZMod (p ^ 2)) + 1) := by
        simpa [Nat.cast_add, Nat.cast_one] using isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (by omega)
      have hu2 : IsUnit (de + (k : ZMod (p ^ 2))) := by
        have h := isUnit_add_p_mul_zmod_sq (b := -(2 : ZMod (p ^ 2))⁻¹)
          (isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (by omega))
        convert h using 1; simp only [de]; push_cast; ring
      have hu3 : IsUnit (ep + (k : ZMod (p ^ 2))) := by
        have h := isUnit_add_p_mul_zmod_sq (b := -1)
          (isUnit_natCast_zmod_sq hp (show 0 < k + 1 by omega) (by omega))
        convert h using 1; simp only [ep]; push_cast; ring
      exact (hu1.mul hu2).mul hu3
    have hu_k : IsUnit ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k) :=
      ((isUnit_factorial_zmod_sq hp (by omega)).mul (isUnit_poch_one_sub_half_p hp hp2 (by omega))).mul
        (isUnit_poch_one_sub_p hp hp2 (by omega))
    have hu_k1 : IsUnit (((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1)) :=
      ((isUnit_factorial_zmod_sq hp (by omega)).mul (isUnit_poch_one_sub_half_p hp hp2 (by omega))).mul
        (isUnit_poch_one_sub_p hp hp2 (by omega))
    have hfac : ((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1) =
        (((k : ZMod (p ^ 2)) + 1) * (de + (k : ZMod (p ^ 2))) * (ep + (k : ZMod (p ^ 2)))) *
          ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k) := by
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, poch_succ, poch_succ]
      ring
    have hinv_rel : ((k : ZMod (p ^ 2)) + 1) * (de + (k : ZMod (p ^ 2))) * (ep + (k : ZMod (p ^ 2))) *
        (((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1))⁻¹ =
        ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k)⁻¹ := by
      apply hu_k.mul_left_cancel
      calc ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k) *
            (((k : ZMod (p ^ 2)) + 1) * (de + (k : ZMod (p ^ 2))) * (ep + (k : ZMod (p ^ 2))) *
              (((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1))⁻¹)
          = ((((k : ZMod (p ^ 2)) + 1) * (de + (k : ZMod (p ^ 2))) * (ep + (k : ZMod (p ^ 2)))) *
              ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k)) *
            (((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1))⁻¹ := by ring
        _ = (((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1)) *
            (((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1))⁻¹ := by rw [← hfac]
        _ = 1 := ZMod.mul_inv_of_unit _ hu_k1
        _ = ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k) *
            ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k)⁻¹ := (ZMod.mul_inv_of_unit _ hu_k).symm
    apply hu_step.mul_left_cancel
    rw [hrec, hih, poch_succ, poch_succ, poch_succ]
    calc (al + (k : ZMod (p ^ 2))) * (be + (k : ZMod (p ^ 2))) * (ga + (k : ZMod (p ^ 2))) *
          (poch al k * poch be k * poch ga k * ((k.factorial : ZMod (p ^ 2)) * poch de k * poch ep k)⁻¹)
        = (al + (k : ZMod (p ^ 2))) * (be + (k : ZMod (p ^ 2))) * (ga + (k : ZMod (p ^ 2))) *
          poch al k * poch be k * poch ga k *
          (((k : ZMod (p ^ 2)) + 1) * (de + (k : ZMod (p ^ 2))) * (ep + (k : ZMod (p ^ 2))) *
            (((k + 1).factorial : ZMod (p ^ 2)) * poch de (k + 1) * poch ep (k + 1))⁻¹) := by
          rw [hinv_rel]; ring
      _ = _ := by ring

/-! ### Part 4: Divisibility by $p$ and $p^2$ of high-degree coefficients of `hypPoly2` -/

private lemma p_dvd_poch_of_mem {p : ℕ} {a : ZMod (p ^ 2)} {k r : ℕ} (hr : r < k)
    (hdiv : ∃ t : ZMod (p ^ 2), a + (r : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * t) :
    ∃ t : ZMod (p ^ 2), poch a k = (p : ZMod (p ^ 2)) * t := by
  obtain ⟨t, ht⟩ := hdiv
  have hmem : r ∈ Finset.range k := Finset.mem_range.mpr hr
  have hsplit := Finset.mul_prod_erase (Finset.range k) (fun i => a + (i : ZMod (p ^ 2))) hmem
  refine ⟨t * ∏ i ∈ (Finset.range k).erase r, (a + (i : ZMod (p ^ 2))), ?_⟩
  unfold poch
  rw [← hsplit, ht]
  ring

/-- For an odd prime $p$, in `ZMod (p ^ 2)` let `a, b` be `(1/8 - p/4, 3/8 - p/4)` when
$p \equiv 1, 3 \pmod 8$, or `(5/8 - p/4, 7/8 - p/4)` when $p \equiv 5, 7 \pmod 8$.
Then every coefficient of `hypPoly2 p a b` of degree $> p/8$ is divisible by $p$, and
for $e(X) = 1$ (resp. $1 - X$), every coefficient of $e(X) \cdot (\text{hypPoly2})^2$ of
degree $> p/2$ vanishes in `ZMod (p ^ 2)`. -/
lemma tail_eq_zero_case13 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 8 = 1 ∨ p % 8 = 3) :
    let inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
    let inv4 : ZMod (p ^ 2) := inv2 ^ 2
    let inv8 : ZMod (p ^ 2) := inv2 ^ 3
    let a : ZMod (p ^ 2) := inv8 - (p : ZMod (p ^ 2)) * inv4
    let b : ZMod (p ^ 2) := 3 * inv8 - (p : ZMod (p ^ 2)) * inv4
    ∀ m, p / 2 < m → ((hypPoly2 p a b) ^ 2).coeff m = 0 := by
  intro inv2 inv4 inv8 a b m hm
  have h2inv := two_mul_inv_zmod_sq hp hp2
  have h8inv : (8 : ZMod (p ^ 2)) * inv8 = 1 := by
    calc (8 : ZMod (p ^ 2)) * inv8 = ((2 : ZMod (p ^ 2)) * inv2) ^ 3 := by simp only [inv8]; ring
      _ = 1 := by rw [h2inv, one_pow]
  have h4inv : (4 : ZMod (p ^ 2)) * inv4 = 1 := by
    calc (4 : ZMod (p ^ 2)) * inv4 = ((2 : ZMod (p ^ 2)) * inv2) ^ 2 := by simp only [inv4]; ring
      _ = 1 := by rw [h2inv, one_pow]
  set d := p / 8
  have hdiv_d : ∀ k, d < k → ∃ t : ZMod (p ^ 2), (hypPoly2 p a b).coeff k = (p : ZMod (p ^ 2)) * t := by
    intro k hk
    rw [coeff_hypPoly2]
    split_ifs
    · rcases hmod with h1 | h3
      · have hpd : 8 * d + 1 = p := by omega
        have hfa : a + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 1 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8a : (8 : ZMod (p ^ 2)) * (a + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [a]
            linear_combination h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc a + (d : ZMod (p ^ 2))
              = inv8 * ((8 : ZMod (p ^ 2)) * (a + (d : ZMod (p ^ 2)))) := by
                  rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8a]; ring
        obtain ⟨t, ht⟩ := p_dvd_poch_of_mem hk ⟨-inv8, hfa⟩
        refine ⟨t * poch b k * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹, ?_⟩
        rw [ht]; ring
      · have hpd : 8 * d + 3 = p := by omega
        have hfb : b + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 3 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8b : (8 : ZMod (p ^ 2)) * (b + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [b]
            linear_combination 3 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc b + (d : ZMod (p ^ 2))
              = inv8 * ((8 : ZMod (p ^ 2)) * (b + (d : ZMod (p ^ 2)))) := by
                  rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8b]; ring
        obtain ⟨t, ht⟩ := p_dvd_poch_of_mem hk ⟨-inv8, hfb⟩
        refine ⟨poch a k * t * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹, ?_⟩
        rw [ht]; ring
    · exact ⟨0, by simp⟩
  have hzero_hi : ∀ k, p / 2 - d < k → (hypPoly2 p a b).coeff k = 0 := by
    intro k hk
    rw [coeff_hypPoly2]
    split_ifs
    · rcases hmod with h1 | h3
      · have hpd : 8 * d + 1 = p := by omega
        have hkd : d < k := by omega
        have hk3d : 3 * d < k := by omega
        have hfa : a + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 1 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8a : (8 : ZMod (p ^ 2)) * (a + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [a]; linear_combination h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc a + (d : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (a + (d : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8a]; ring
        have hfb : b + ((3 * d : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * inv8 := by
          have hcz : (8 : ZMod (p ^ 2)) * ((3 * d : ℕ) : ZMod (p ^ 2)) + 3 = 3 * (p : ZMod (p ^ 2)) := by
            have h3p : 8 * (3 * d) + 3 = 3 * p := by omega
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h3p
          have h8b : (8 : ZMod (p ^ 2)) * (b + ((3 * d : ℕ) : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) := by
            simp only [b]; linear_combination 3 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc b + ((3 * d : ℕ) : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (b + ((3 * d : ℕ) : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * inv8 := by rw [h8b]; ring
        obtain ⟨t1, ht1⟩ := p_dvd_poch_of_mem hkd ⟨-inv8, hfa⟩
        obtain ⟨t2, ht2⟩ := p_dvd_poch_of_mem hk3d ⟨inv8, hfb⟩
        rw [ht1, ht2]
        have hp2z := p_sq_eq_zero_zmod_sq p
        linear_combination t1 * t2 * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹ * hp2z
      · have hpd : 8 * d + 3 = p := by omega
        have hkd : d < k := by omega
        have hk3d : 3 * d + 1 < k := by omega
        have hfb : b + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 3 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8b : (8 : ZMod (p ^ 2)) * (b + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [b]; linear_combination 3 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc b + (d : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (b + (d : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8b]; ring
        have hfa : a + ((3 * d + 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * inv8 := by
          have hcz : (8 : ZMod (p ^ 2)) * ((3 * d + 1 : ℕ) : ZMod (p ^ 2)) + 1 = 3 * (p : ZMod (p ^ 2)) := by
            have h3p : 8 * (3 * d + 1) + 1 = 3 * p := by omega
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h3p
          have h8a : (8 : ZMod (p ^ 2)) * (a + ((3 * d + 1 : ℕ) : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) := by
            simp only [a]; linear_combination h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc a + ((3 * d + 1 : ℕ) : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (a + ((3 * d + 1 : ℕ) : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * inv8 := by rw [h8a]; ring
        obtain ⟨t1, ht1⟩ := p_dvd_poch_of_mem hk3d ⟨inv8, hfa⟩
        obtain ⟨t2, ht2⟩ := p_dvd_poch_of_mem hkd ⟨-inv8, hfb⟩
        rw [ht1, ht2]
        have hp2z := p_sq_eq_zero_zmod_sq p
        linear_combination t1 * t2 * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹ * hp2z
    · rfl
  rw [sq (hypPoly2 p a b), coeff_mul]
  apply Finset.sum_eq_zero
  intro x hx
  have hsum : x.1 + x.2 = m := Finset.mem_antidiagonal.mp hx
  by_cases h1 : d < x.1
  · by_cases h2 : d < x.2
    · obtain ⟨t1, ht1⟩ := hdiv_d x.1 h1
      obtain ⟨t2, ht2⟩ := hdiv_d x.2 h2
      rw [ht1, ht2]
      have hp2z := p_sq_eq_zero_zmod_sq p
      linear_combination t1 * t2 * hp2z
    · rw [hzero_hi x.1 (by omega), zero_mul]
  · rw [hzero_hi x.2 (by omega), mul_zero]

lemma tail_eq_zero_case57 (p : ℕ) (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : p % 8 = 5 ∨ p % 8 = 7) :
    let inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
    let inv4 : ZMod (p ^ 2) := inv2 ^ 2
    let inv8 : ZMod (p ^ 2) := inv2 ^ 3
    let a' : ZMod (p ^ 2) := 5 * inv8 - (p : ZMod (p ^ 2)) * inv4
    let b' : ZMod (p ^ 2) := 7 * inv8 - (p : ZMod (p ^ 2)) * inv4
    ∀ m, p / 2 < m → ((1 - X) * (hypPoly2 p a' b') ^ 2).coeff m = 0 := by
  intro inv2 inv4 inv8 a' b' m hm
  have h2inv := two_mul_inv_zmod_sq hp hp2
  have h8inv : (8 : ZMod (p ^ 2)) * inv8 = 1 := by
    calc (8 : ZMod (p ^ 2)) * inv8 = ((2 : ZMod (p ^ 2)) * inv2) ^ 3 := by simp only [inv8]; ring
      _ = 1 := by rw [h2inv, one_pow]
  have h4inv : (4 : ZMod (p ^ 2)) * inv4 = 1 := by
    calc (4 : ZMod (p ^ 2)) * inv4 = ((2 : ZMod (p ^ 2)) * inv2) ^ 2 := by simp only [inv4]; ring
      _ = 1 := by rw [h2inv, one_pow]
  set d := p / 8
  have hdiv_d : ∀ k, d < k → ∃ t : ZMod (p ^ 2), (hypPoly2 p a' b').coeff k = (p : ZMod (p ^ 2)) * t := by
    intro k hk
    rw [coeff_hypPoly2]
    split_ifs
    · rcases hmod with h5 | h7
      · have hpd : 8 * d + 5 = p := by omega
        have hfa : a' + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 5 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8a : (8 : ZMod (p ^ 2)) * (a' + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [a']; linear_combination 5 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc a' + (d : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (a' + (d : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8a]; ring
        obtain ⟨t, ht⟩ := p_dvd_poch_of_mem hk ⟨-inv8, hfa⟩
        refine ⟨t * poch b' k * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹, ?_⟩
        rw [ht]; ring
      · have hpd : 8 * d + 7 = p := by omega
        have hfb : b' + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 7 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8b : (8 : ZMod (p ^ 2)) * (b' + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [b']; linear_combination 7 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc b' + (d : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (b' + (d : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8b]; ring
        obtain ⟨t, ht⟩ := p_dvd_poch_of_mem hk ⟨-inv8, hfb⟩
        refine ⟨poch a' k * t * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹, ?_⟩
        rw [ht]; ring
    · exact ⟨0, by simp⟩
  have hzero_hi : ∀ k, p / 2 - 1 - d < k → (hypPoly2 p a' b').coeff k = 0 := by
    intro k hk
    rw [coeff_hypPoly2]
    split_ifs
    · rcases hmod with h5 | h7
      · have hpd : 8 * d + 5 = p := by omega
        have hkd : d < k := by omega
        have hk3d : 3 * d + 1 < k := by omega
        have hfa : a' + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 5 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8a : (8 : ZMod (p ^ 2)) * (a' + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [a']; linear_combination 5 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc a' + (d : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (a' + (d : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8a]; ring
        have hfb : b' + ((3 * d + 1 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * inv8 := by
          have hcz : (8 : ZMod (p ^ 2)) * ((3 * d + 1 : ℕ) : ZMod (p ^ 2)) + 7 = 3 * (p : ZMod (p ^ 2)) := by
            have h3p : 8 * (3 * d + 1) + 7 = 3 * p := by omega
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h3p
          have h8b : (8 : ZMod (p ^ 2)) * (b' + ((3 * d + 1 : ℕ) : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) := by
            simp only [b']; linear_combination 7 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc b' + ((3 * d + 1 : ℕ) : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (b' + ((3 * d + 1 : ℕ) : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * inv8 := by rw [h8b]; ring
        obtain ⟨t1, ht1⟩ := p_dvd_poch_of_mem hkd ⟨-inv8, hfa⟩
        obtain ⟨t2, ht2⟩ := p_dvd_poch_of_mem hk3d ⟨inv8, hfb⟩
        rw [ht1, ht2]
        have hp2z := p_sq_eq_zero_zmod_sq p
        linear_combination t1 * t2 * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹ * hp2z
      · have hpd : 8 * d + 7 = p := by omega
        have hkd : d < k := by omega
        have hk3d : 3 * d + 2 < k := by omega
        have hfb : b' + (d : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * (-inv8) := by
          have hcz : (8 : ZMod (p ^ 2)) * (d : ZMod (p ^ 2)) + 7 = (p : ZMod (p ^ 2)) := by
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hpd
          have h8b : (8 : ZMod (p ^ 2)) * (b' + (d : ZMod (p ^ 2))) = -(p : ZMod (p ^ 2)) := by
            simp only [b']; linear_combination 7 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc b' + (d : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (b' + (d : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * (-inv8) := by rw [h8b]; ring
        have hfa : a' + ((3 * d + 2 : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) * inv8 := by
          have hcz : (8 : ZMod (p ^ 2)) * ((3 * d + 2 : ℕ) : ZMod (p ^ 2)) + 5 = 3 * (p : ZMod (p ^ 2)) := by
            have h3p : 8 * (3 * d + 2) + 5 = 3 * p := by omega
            simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) h3p
          have h8a : (8 : ZMod (p ^ 2)) * (a' + ((3 * d + 2 : ℕ) : ZMod (p ^ 2))) = (p : ZMod (p ^ 2)) := by
            simp only [a']; linear_combination 5 * h8inv - 2 * (p : ZMod (p ^ 2)) * h4inv + hcz
          calc a' + ((3 * d + 2 : ℕ) : ZMod (p ^ 2)) = inv8 * ((8 : ZMod (p ^ 2)) * (a' + ((3 * d + 2 : ℕ) : ZMod (p ^ 2)))) := by
                rw [← mul_assoc, mul_comm inv8, h8inv, one_mul]
            _ = (p : ZMod (p ^ 2)) * inv8 := by rw [h8a]; ring
        obtain ⟨t1, ht1⟩ := p_dvd_poch_of_mem hk3d ⟨inv8, hfa⟩
        obtain ⟨t2, ht2⟩ := p_dvd_poch_of_mem hkd ⟨-inv8, hfb⟩
        rw [ht1, ht2]
        have hp2z := p_sq_eq_zero_zmod_sq p
        linear_combination t1 * t2 * ((k.factorial : ZMod (p ^ 2)) * poch (1 - (p : ZMod (p ^ 2)) * inv2) k)⁻¹ * hp2z
    · rfl
  have hsq_zero : ∀ n, p / 2 ≤ n → ((hypPoly2 p a' b') ^ 2).coeff n = 0 := by
    intro n hn
    rw [sq (hypPoly2 p a' b'), coeff_mul]
    apply Finset.sum_eq_zero
    intro x hx
    have hsum : x.1 + x.2 = n := Finset.mem_antidiagonal.mp hx
    by_cases h1 : d < x.1
    · by_cases h2 : d < x.2
      · obtain ⟨t1, ht1⟩ := hdiv_d x.1 h1
        obtain ⟨t2, ht2⟩ := hdiv_d x.2 h2
        rw [ht1, ht2]
        have hp2z := p_sq_eq_zero_zmod_sq p
        linear_combination t1 * t2 * hp2z
      · rw [hzero_hi x.1 (by omega), zero_mul]
    · rw [hzero_hi x.2 (by omega), mul_zero]
  rw [sub_mul, one_mul, coeff_sub, coeff_X_mul]
  cases m with
  | zero => omega
  | succ m =>
    simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    rw [hsq_zero (m + 1) (by omega), hsq_zero m (by omega), sub_self]

/-! ### Part 5: Main Square-Lift Reduction to `ZMod p` -/

/-- The mod-$p$ truncated ${}_2F_1$ polynomial $G_p(X) \in \mathbb{F}_p[X]$ of degree $\le \lfloor p/8 \rfloor$. -/
noncomputable def gModP (p : ℕ) : Polynomial (ZMod p) :=
  let inv8 : ZMod p := (8 : ZMod p)⁻¹
  let ab : ZMod p × ZMod p :=
    if p % 8 = 1 ∨ p % 8 = 3 then (inv8, 3 * inv8) else (5 * inv8, 7 * inv8)
  ∑ k ∈ Finset.range (p / 8 + 1),
    C (poch ab.1 k * poch ab.2 k * ((k.factorial : ZMod p) ^ 2)⁻¹) * X ^ k

/-- Reduction homomorphism `ZMod (p ^ 2) →+* ZMod p`. -/
private def redP (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private lemma redP_p (p : ℕ) : redP p (p : ZMod (p ^ 2)) = 0 := by
  simp [redP]

private lemma redP_inv_of_isUnit {p : ℕ} [Fact p.Prime] {u : ZMod (p ^ 2)} (hu : IsUnit u) :
    redP p (u⁻¹) = (redP p u)⁻¹ := by
  have h1 : redP p u * redP p u⁻¹ = 1 := by
    rw [← map_mul, ZMod.mul_inv_of_unit u hu, map_one]
  exact (inv_eq_of_mul_eq_one_right h1).symm

private lemma sq_eq_zero_of_redP_eq_zero {p : ℕ} [Fact p.Prime] {x : ZMod (p ^ 2)}
    (hx : redP p x = 0) : x ^ 2 = 0 := by
  have hp : p.Prime := Fact.out
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hdvd : p ∣ x.val := by
    have h1 : (x.val : ZMod p) = 0 := by
      have hcast : redP p (x.val : ZMod (p ^ 2)) = (x.val : ZMod p) := map_natCast (redP p) x.val
      rw [ZMod.natCast_zmod_val] at hcast
      rw [← hcast, hx]
    exact (ZMod.natCast_eq_zero_iff x.val p).mp h1
  obtain ⟨k, hk⟩ := hdvd
  have hx_eq : x = (p : ZMod (p ^ 2)) * (k : ZMod (p ^ 2)) := by
    have hval : (x.val : ZMod (p ^ 2)) = x := ZMod.natCast_zmod_val x
    rw [← hval, hk, Nat.cast_mul]
  rw [hx_eq, mul_pow, p_sq_eq_zero_zmod_sq, zero_mul]

/-- **Main Theorem of Module 2:**
For any odd prime $p$, if `gModP p` vanishes at $-1/4 \in \mathbb{F}_p$, then
$\sum_{k=0}^{p-1} a(k) = 0$ in `ZMod (p ^ 2)`. -/
theorem sum_a179524_eq_zero_of_gModP_eval_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hG : (gModP p).eval (-(4 : ZMod p)⁻¹) = 0) :
    (∑ k ∈ Finset.range p, (a179524 k : ZMod (p ^ 2))) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  set inv2 : ZMod (p ^ 2) := (2 : ZMod (p ^ 2))⁻¹
  set inv4 : ZMod (p ^ 2) := inv2 ^ 2
  set inv8 : ZMod (p ^ 2) := inv2 ^ 3
  set c : ZMod (p ^ 2) := 1 - (p : ZMod (p ^ 2)) * inv2
  have h2inv : (2 : ZMod (p ^ 2)) * inv2 = 1 := two_mul_inv_zmod_sq hp hp2
  have h4inv : (4 : ZMod (p ^ 2)) * inv4 = 1 := by
    calc (4 : ZMod (p ^ 2)) * inv4 = ((2 : ZMod (p ^ 2)) * inv2) ^ 2 := by simp only [inv4]; ring
      _ = 1 := by rw [h2inv, one_pow]
  have h8inv : (8 : ZMod (p ^ 2)) * inv8 = 1 := by
    calc (8 : ZMod (p ^ 2)) * inv8 = ((2 : ZMod (p ^ 2)) * inv2) ^ 3 := by simp only [inv8]; ring
      _ = 1 := by rw [h2inv, one_pow]
  have hred_inv4 : redP p inv4 = (4 : ZMod p)⁻¹ := by
    have h1 : (4 : ZMod p) * redP p inv4 = 1 := by
      have := congrArg (redP p) h4inv
      simpa [map_mul, map_ofNat, map_one] using this
    exact (inv_eq_of_mul_eq_one_right h1).symm
  have hred_inv8 : redP p inv8 = (8 : ZMod p)⁻¹ := by
    have h1 : (8 : ZMod p) * redP p inv8 = 1 := by
      have := congrArg (redP p) h8inv
      simpa [map_mul, map_ofNat, map_one] using this
    exact (inv_eq_of_mul_eq_one_right h1).symm
  rw [sum_a179524_zmod_sq p hp hp2]
  suffices hsum0 :
      ∑ m ∈ Finset.range (p / 2 + 1),
        poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
        poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
        ((m.factorial : ZMod (p ^ 2)) * poch c m * poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ *
        (-inv4) ^ m = 0 by
    rw [hsum0, mul_zero]
  set a : ZMod (p ^ 2) := inv8 - (p : ZMod (p ^ 2)) * inv4
  set b : ZMod (p ^ 2) := 3 * inv8 - (p : ZMod (p ^ 2)) * inv4
  have hc_rel : 2 * c = 2 * a + 2 * b + 1 := by
    simp only [c, a, b]
    have h28 : (8 : ZMod (p ^ 2)) * inv8 = 1 := h8inv
    have h24 : (4 : ZMod (p ^ 2)) * inv4 = 1 := h4inv
    have h22 : (2 : ZMod (p ^ 2)) * inv2 = 1 := h2inv
    -- 2*(1 - p*inv2) = 2 - p; 2*a + 2*b + 1 = 8*inv8 - 4*p*inv4 + 1 = 2 - p!
    linear_combination -h28 + (p : ZMod (p ^ 2)) * h24 - (p : ZMod (p ^ 2)) * h22
  have h2a : 2 * a = inv4 - (p : ZMod (p ^ 2)) * inv2 := by
    simp only [a, inv4, inv8]
    linear_combination (inv2 ^ 2 - (p : ZMod (p ^ 2)) * inv2) * h2inv
  have h2b : 2 * b = 3 * inv4 - (p : ZMod (p ^ 2)) * inv2 := by
    simp only [b, inv4, inv8]
    linear_combination (3 * inv2 ^ 2 - (p : ZMod (p ^ 2)) * inv2) * h2inv
  have hab : a + b = inv2 - (p : ZMod (p ^ 2)) * inv2 := by
    simp only [a, b, inv4, inv8]
    linear_combination (2 * inv2 ^ 2 + inv2) * h2inv - (p : ZMod (p ^ 2)) * inv2 * h2inv
  have h2ab : 2 * a + 2 * b = 1 - (p : ZMod (p ^ 2)) := by
    have hc' : 2 * (1 - (p : ZMod (p ^ 2)) * inv2) = 2 * a + 2 * b + 1 := hc_rel
    linear_combination -hc' - (p : ZMod (p ^ 2)) * h2inv
  have hmod8 : (p % 8 = 1 ∨ p % 8 = 3) ∨ (p % 8 = 5 ∨ p % 8 = 7) := by omega
  rcases hmod8 with h13 | h57
  · -- Case p ≡ 1, 3 (mod 8): W = (hypPoly2 p a b)^2
    set G := hypPoly2 p a b
    set W := G ^ 2
    have hL2 : ∀ k < p / 2, (hypOp2 a b c G).coeff k = 0 :=
      fun k hk => coeff_hypOp2_hypPoly2_eq_zero p hp hp2 a b hk
    have hL3 : ∀ k < p / 2, (hypOp3 (2 * a) (2 * b) (a + b) c (2 * a + 2 * b) W).coeff k = 0 := by
      intro k hk
      rw [hypOp3_sq_eq a b c hc_rel G, coeff_add]
      have h1 : (2 * X * G * derivative (hypOp2 a b c G)).coeff k = 0 := by
        have hrew : 2 * X * G * derivative (hypOp2 a b c G) =
            X * (2 * G) * derivative (hypOp2 a b c G) := by ring
        rw [hrew]
        exact coeff_X_mul_derivative_eq_zero_of_lt hL2 hk
      have h2 : ((6 * X * derivative G + C (4 * a + 4 * b) * G) * hypOp2 a b c G).coeff k = 0 :=
        coeff_mul_eq_zero_of_lt hL2 hk
      rw [h1, h2, add_zero]
    have hW_coeff : ∀ m ≤ p / 2,
        W.coeff m =
          poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          ((m.factorial : ZMod (p ^ 2)) * poch c m * poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ := by
      intro m hm
      have hW0 : W.coeff 0 = 1 := by
        simp only [W]
        rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, coeff_hypPoly2_zero, one_pow]
      have hL3' : ∀ k < p / 2,
          (hypOp3 (inv4 - (p : ZMod (p ^ 2)) * inv2) (3 * inv4 - (p : ZMod (p ^ 2)) * inv2)
            (inv2 - (p : ZMod (p ^ 2)) * inv2) c (1 - (p : ZMod (p ^ 2))) W).coeff k = 0 := by
        intro k hk
        have h := hL3 k hk
        rwa [h2ab, h2a, h2b, hab] at h
      have h := coeff_eq_target_of_hypOp3 p hp hp2 _ _ _ W hW0 hL3' m hm
      convert h using 1; ring
    have hW_eval : W.eval (-inv4) =
        ∑ m ∈ Finset.range (p / 2 + 1),
          poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          ((m.factorial : ZMod (p ^ 2)) * poch c m * poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ *
          (-inv4) ^ m := by
      rw [Polynomial.eval_eq_sum_range' (n := p / 2 + 1)]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [hW_coeff m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      · by_cases hW0 : W = 0
        · simp [hW0]
        · refine lt_of_le_of_lt ?_ (Nat.lt_succ_self (p / 2))
          by_contra hgt
          push Not at hgt
          have hlc : W.coeff W.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hW0
          exact hlc (tail_eq_zero_case13 p hp hp2 h13 W.natDegree hgt)
    rw [← hW_eval]
    simp only [W, eval_pow]
    apply sq_eq_zero_of_redP_eq_zero
    -- Show redP p (G.eval (-inv4)) = (gModP p).eval (-(4 : ZMod p)⁻¹) = 0!
    have hred_eval : redP p (G.eval (-inv4)) = (gModP p).eval (-(4 : ZMod p)⁻¹) := by
      have hG_map : G.map (redP p) = gModP p := by
        ext k
        rw [coeff_map, coeff_hypPoly2]
        unfold gModP
        simp only [h13, ↓reduceIte, finsetSum_coeff]
        have hterm : ∀ j ∈ Finset.range (p / 8 + 1),
            (C (poch (8 : ZMod p)⁻¹ j * poch (3 * (8 : ZMod p)⁻¹) j *
              ((j.factorial : ZMod p) ^ 2)⁻¹) * X ^ j).coeff k =
            if j = k then poch (8 : ZMod p)⁻¹ k * poch (3 * (8 : ZMod p)⁻¹) k *
              ((k.factorial : ZMod p) ^ 2)⁻¹ else 0 := by
          intro j _
          rw [coeff_C_mul, coeff_X_pow]
          by_cases hjk : j = k
          · subst hjk; simp
          · simp [hjk, Ne.symm hjk]
        rw [Finset.sum_congr rfl hterm]
        by_cases hkd : k ≤ p / 8
        · have hkh : k ≤ p / 2 := by omega
          simp only [hkh, ↓reduceIte]
          rw [Finset.sum_ite_eq' (Finset.range (p / 8 + 1)) k]
          simp only [Finset.mem_range, show k < p / 8 + 1 by omega, ↓reduceIte]
          have hpoch_map : ∀ (x : ZMod (p ^ 2)), redP p (poch x k) = poch (redP p x) k := by
            intro x; unfold poch; simp [map_prod, map_add]
          have hred_a : redP p a = (8 : ZMod p)⁻¹ := by
            simp [a, map_sub, map_mul, hred_inv8]
          have hred_b : redP p b = 3 * (8 : ZMod p)⁻¹ := by
            simp [b, map_sub, map_mul, map_ofNat, hred_inv8]
          have hred_c : redP p c = 1 := by
            simp [c, map_sub, map_mul]
          have hpoch_1 : poch (1 : ZMod p) k = (k.factorial : ZMod p) := by
            suffices h : ∀ r : ℕ, poch (1 : ZMod p) r = (r.factorial : ZMod p) from h k
            intro r
            induction r with
            | zero => simp [poch]
            | succ r ihr =>
              rw [poch_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ihr]
              ring
          have hu_den : IsUnit ((k.factorial : ZMod (p ^ 2)) * poch c k) :=
            (isUnit_factorial_zmod_sq hp (by omega)).mul (isUnit_poch_one_sub_half_p hp hp2 hkh)
          rw [map_mul, map_mul, hpoch_map, hpoch_map, hred_a, hred_b, redP_inv_of_isUnit hu_den,
            map_mul, map_natCast, hpoch_map, hred_c, hpoch_1, sq]
        · rw [Finset.sum_ite_eq' (Finset.range (p / 8 + 1)) k]
          simp only [Finset.mem_range, show ¬ k < p / 8 + 1 by omega, ↓reduceIte]
          split_ifs with hkh
          · -- k > p / 8, so poch a k * poch b k is divisible by p -> redP = 0!
            have hpoch_map : ∀ (x : ZMod (p ^ 2)), redP p (poch x k) = poch (redP p x) k := by
              intro x; unfold poch; simp [map_prod, map_add]
            have hred_a : redP p a = (8 : ZMod p)⁻¹ := by
              simp [a, map_sub, map_mul, hred_inv8]
            have hred_b : redP p b = 3 * (8 : ZMod p)⁻¹ := by
              simp [b, map_sub, map_mul, map_ofNat, hred_inv8]
            have h8ne : (8 : ZMod p) ≠ 0 := by
              intro h0
              have hdvd := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using h0)
              have h2d : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 3)
              exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
            have h8p : (8 : ZMod p) * (8 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h8ne
            rw [map_mul, map_mul, hpoch_map, hpoch_map, hred_a, hred_b]
            have hzero : poch (8 : ZMod p)⁻¹ k = 0 ∨ poch (3 * (8 : ZMod p)⁻¹) k = 0 := by
              rcases h13 with h1 | h3
              · left
                unfold poch
                apply Finset.prod_eq_zero (Finset.mem_range.mpr (show p / 8 < k by omega))
                apply mul_left_cancel₀ h8ne
                have hnat : 1 + 8 * (p / 8) = p := by omega
                have hcz : (1 : ZMod p) + 8 * ((p / 8 : ℕ) : ZMod p) = 0 := by
                  have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
                  simpa [Nat.cast_add, Nat.cast_mul] using h
                linear_combination h8p + hcz
              · right
                unfold poch
                apply Finset.prod_eq_zero (Finset.mem_range.mpr (show p / 8 < k by omega))
                apply mul_left_cancel₀ h8ne
                have hnat : 3 + 8 * (p / 8) = p := by omega
                have hcz : (3 : ZMod p) + 8 * ((p / 8 : ℕ) : ZMod p) = 0 := by
                  have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
                  simpa [Nat.cast_add, Nat.cast_mul] using h
                linear_combination 3 * h8p + hcz
            rcases hzero with h0 | h0 <;> simp [h0]
          · simp
      rw [← hG_map]
      have harg : (-(4 : ZMod p)⁻¹) = redP p (-inv4) := by simp [map_neg, hred_inv4]
      rw [harg, Polynomial.eval_map_apply]
    rw [hred_eval, hG]
  · -- Case p ≡ 5, 7 (mod 8): W = (1 - X) * (hypPoly2 p a' b')^2
    set a' : ZMod (p ^ 2) := 5 * inv8 - (p : ZMod (p ^ 2)) * inv4
    set b' : ZMod (p ^ 2) := 7 * inv8 - (p : ZMod (p ^ 2)) * inv4
    have ha'_eq : c - b = a' := by
      simp only [c, b, a', inv4, inv8]
      linear_combination -(4 * inv2 ^ 2 + 2 * inv2 + 1) * h2inv + (p : ZMod (p ^ 2)) * inv2 * h2inv
    have hb'_eq : c - a = b' := by
      simp only [c, a, b', inv4, inv8]
      linear_combination -(4 * inv2 ^ 2 + 2 * inv2 + 1) * h2inv + (p : ZMod (p ^ 2)) * inv2 * h2inv
    set G := hypPoly2 p a' b'
    set W := (1 - X) * G ^ 2
    have hL2 : ∀ k < p / 2, (hypOp2 a' b' c G).coeff k = 0 :=
      fun k hk => coeff_hypOp2_hypPoly2_eq_zero p hp hp2 a' b' hk
    have hL2_symm : hypOp2 (c - a) (c - b) c G = hypOp2 a' b' c G := by
      rw [ha'_eq, hb'_eq]; unfold hypOp2; ring
    have hL3 : ∀ k < p / 2, (hypOp3 (2 * a) (2 * b) (a + b) c (2 * a + 2 * b) W).coeff k = 0 := by
      intro k hk
      rw [hypOp3_one_sub_X_mul_sq_eq a b c hc_rel G, hL2_symm, coeff_add]
      have h1 : (2 * X * (1 - X) * G * derivative (hypOp2 a' b' c G)).coeff k = 0 := by
        have hrew : 2 * X * (1 - X) * G * derivative (hypOp2 a' b' c G) =
            X * (2 * (1 - X) * G) * derivative (hypOp2 a' b' c G) := by ring
        rw [hrew]
        exact coeff_X_mul_derivative_eq_zero_of_lt hL2 hk
      have h2 : ((6 * X * (1 - X) * derivative G +
          (C (4 * a + 4 * b) * (1 - X) - 4 * X) * G) * hypOp2 a' b' c G).coeff k = 0 :=
        coeff_mul_eq_zero_of_lt hL2 hk
      rw [h1, h2, add_zero]
    have hW_coeff : ∀ m ≤ p / 2,
        W.coeff m =
          poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          ((m.factorial : ZMod (p ^ 2)) * poch c m * poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ := by
      intro m hm
      have hW0 : W.coeff 0 = 1 := by
        simp only [W]
        rw [coeff_zero_eq_eval_zero, eval_mul, eval_sub, eval_one, eval_X, sub_zero, one_mul,
          eval_pow, ← coeff_zero_eq_eval_zero, coeff_hypPoly2_zero, one_pow]
      have hL3' : ∀ k < p / 2,
          (hypOp3 (inv4 - (p : ZMod (p ^ 2)) * inv2) (3 * inv4 - (p : ZMod (p ^ 2)) * inv2)
            (inv2 - (p : ZMod (p ^ 2)) * inv2) c (1 - (p : ZMod (p ^ 2))) W).coeff k = 0 := by
        intro k hk
        have h := hL3 k hk
        rwa [h2ab, h2a, h2b, hab] at h
      have h := coeff_eq_target_of_hypOp3 p hp hp2 _ _ _ W hW0 hL3' m hm
      convert h using 1; ring
    have hW_eval : W.eval (-inv4) =
        ∑ m ∈ Finset.range (p / 2 + 1),
          poch (inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (inv2 - (p : ZMod (p ^ 2)) * inv2) m *
          poch (3 * inv4 - (p : ZMod (p ^ 2)) * inv2) m *
          ((m.factorial : ZMod (p ^ 2)) * poch c m * poch (1 - (p : ZMod (p ^ 2))) m)⁻¹ *
          (-inv4) ^ m := by
      rw [Polynomial.eval_eq_sum_range' (n := p / 2 + 1)]
      · refine Finset.sum_congr rfl fun m hm => ?_
        rw [hW_coeff m (Nat.lt_succ_iff.mp (Finset.mem_range.mp hm))]
      · by_cases hW0 : W = 0
        · simp [hW0]
        · refine lt_of_le_of_lt ?_ (Nat.lt_succ_self (p / 2))
          by_contra hgt
          rw [not_le] at hgt
          have hlc : W.coeff W.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hW0
          exact hlc (tail_eq_zero_case57 p hp hp2 h57 W.natDegree hgt)
    rw [← hW_eval]
    simp only [W, eval_mul, eval_sub, eval_one, eval_X, eval_pow]
    have hsq0 : (G.eval (-inv4)) ^ 2 = 0 := by
      apply sq_eq_zero_of_redP_eq_zero
      have hred_eval : redP p (G.eval (-inv4)) = (gModP p).eval (-(4 : ZMod p)⁻¹) := by
        have hG_map : G.map (redP p) = gModP p := by
          ext k
          rw [coeff_map, coeff_hypPoly2]
          unfold gModP
          have hnot13 : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
          simp only [hnot13, ↓reduceIte, finsetSum_coeff]
          have hterm : ∀ j ∈ Finset.range (p / 8 + 1),
              (C (poch (5 * (8 : ZMod p)⁻¹) j * poch (7 * (8 : ZMod p)⁻¹) j *
                ((j.factorial : ZMod p) ^ 2)⁻¹) * X ^ j).coeff k =
              if j = k then poch (5 * (8 : ZMod p)⁻¹) k * poch (7 * (8 : ZMod p)⁻¹) k *
                ((k.factorial : ZMod p) ^ 2)⁻¹ else 0 := by
            intro j _
            rw [coeff_C_mul, coeff_X_pow]
            by_cases hjk : j = k
            · subst hjk; simp
            · simp [hjk, Ne.symm hjk]
          rw [Finset.sum_congr rfl hterm]
          by_cases hkd : k ≤ p / 8
          · have hkh : k ≤ p / 2 := by omega
            simp only [hkh, ↓reduceIte]
            rw [Finset.sum_ite_eq' (Finset.range (p / 8 + 1)) k]
            simp only [Finset.mem_range, show k < p / 8 + 1 by omega, ↓reduceIte]
            have hpoch_map : ∀ (x : ZMod (p ^ 2)), redP p (poch x k) = poch (redP p x) k := by
              intro x; unfold poch; simp [map_prod, map_add]
            have hred_a' : redP p a' = 5 * (8 : ZMod p)⁻¹ := by
              simp [a', map_sub, map_mul, map_ofNat, hred_inv8]
            have hred_b' : redP p b' = 7 * (8 : ZMod p)⁻¹ := by
              simp [b', map_sub, map_mul, map_ofNat, hred_inv8]
            have hred_c : redP p c = 1 := by
              simp [c, map_sub, map_mul]
            have hpoch_1 : poch (1 : ZMod p) k = (k.factorial : ZMod p) := by
              suffices h : ∀ r : ℕ, poch (1 : ZMod p) r = (r.factorial : ZMod p) from h k
              intro r
              induction r with
              | zero => simp [poch]
              | succ r ihr =>
                rw [poch_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, ihr]
                ring
            have hu_den : IsUnit ((k.factorial : ZMod (p ^ 2)) * poch c k) :=
              (isUnit_factorial_zmod_sq hp (by omega)).mul (isUnit_poch_one_sub_half_p hp hp2 hkh)
            rw [map_mul, map_mul, hpoch_map, hpoch_map, hred_a', hred_b', redP_inv_of_isUnit hu_den,
              map_mul, map_natCast, hpoch_map, hred_c, hpoch_1, sq]
          · rw [Finset.sum_ite_eq' (Finset.range (p / 8 + 1)) k]
            simp only [Finset.mem_range, show ¬ k < p / 8 + 1 by omega, ↓reduceIte]
            split_ifs with hkh
            · have hpoch_map : ∀ (x : ZMod (p ^ 2)), redP p (poch x k) = poch (redP p x) k := by
                intro x; unfold poch; simp [map_prod, map_add]
              have hred_a' : redP p a' = 5 * (8 : ZMod p)⁻¹ := by
                simp [a', map_sub, map_mul, map_ofNat, hred_inv8]
              have hred_b' : redP p b' = 7 * (8 : ZMod p)⁻¹ := by
                simp [b', map_sub, map_mul, map_ofNat, hred_inv8]
              have h8ne : (8 : ZMod p) ≠ 0 := by
                intro h0
                have hdvd := (ZMod.natCast_eq_zero_iff 8 p).mp (by simpa using h0)
                have h2d : p ∣ 2 := hp.dvd_of_dvd_pow (by simpa using hdvd : p ∣ 2 ^ 3)
                exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2d)
              have h8p : (8 : ZMod p) * (8 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h8ne
              rw [map_mul, map_mul, hpoch_map, hpoch_map, hred_a', hred_b']
              have hzero : poch (5 * (8 : ZMod p)⁻¹) k = 0 ∨ poch (7 * (8 : ZMod p)⁻¹) k = 0 := by
                rcases h57 with h5 | h7
                · left
                  unfold poch
                  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show p / 8 < k by omega))
                  apply mul_left_cancel₀ h8ne
                  have hnat : 5 + 8 * (p / 8) = p := by omega
                  have hcz : (5 : ZMod p) + 8 * ((p / 8 : ℕ) : ZMod p) = 0 := by
                    have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
                    simpa [Nat.cast_add, Nat.cast_mul] using h
                  linear_combination 5 * h8p + hcz
                · right
                  unfold poch
                  apply Finset.prod_eq_zero (Finset.mem_range.mpr (show p / 8 < k by omega))
                  apply mul_left_cancel₀ h8ne
                  have hnat : 7 + 8 * (p / 8) = p := by omega
                  have hcz : (7 : ZMod p) + 8 * ((p / 8 : ℕ) : ZMod p) = 0 := by
                    have h := congrArg (Nat.cast : ℕ → ZMod p) hnat
                    simpa [Nat.cast_add, Nat.cast_mul] using h
                  linear_combination 7 * h8p + hcz
              rcases hzero with h0 | h0 <;> simp [h0]
            · simp
        rw [← hG_map]
        have harg : (-(4 : ZMod p)⁻¹) = redP p (-inv4) := by simp [map_neg, hred_inv4]
        rw [harg, Polynomial.eval_map_apply]
      rw [hred_eval, hG]
    rw [hsq0, mul_zero]

end Oeis179524Conj3
