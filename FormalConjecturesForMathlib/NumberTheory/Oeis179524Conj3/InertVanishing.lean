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

public import FormalConjecturesForMathlib.NumberTheory.Oeis179524Conj3.ClausenModP2
public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity

/-!
# Inert-prime vanishing via degree-5 CM endomorphism over $\mathbb{F}_p[\sqrt{5}]$

For every prime $p \equiv 11, 13, 17, 19 \pmod{20}$, we have $\left(\frac{-5}{p}\right) = -1$.
This file proves that `(gModP p).eval (-4⁻¹) = 0` in $\mathbb{F}_p$, and combines it with
`ClausenModP2.sum_a179524_eq_zero_of_gModP_eval_eq_zero` to establish OEIS A179524 Conjecture 3:
$$
  \sum_{k=0}^{p-1} a(k) \equiv 0 \pmod{p^2}.
$$

The proof uses two completely elementary ingredients over the quadratic ring
$R = \mathbb{F}_p[\sqrt{5}]$:
1. An explicit degree-5 CM endomorphism $g(z) = N(z)/D(z)$ of the Legendre-type quartic
   $y^2 = Q(z) = 1 - 2z^2 + A z^4$ with $A = (2 + \sqrt{5})/4$, satisfying the exact polynomial
   identity $(N'D - ND')^2 Q = D^4 + 10 N^2 D^2 + 25 A N^4$. Taking the Cartier coefficient
   $[z^{p-1}]$ yields $(-5)^{(p-1)/2} [z^{p-1}] Q^h = [z^{p-1}] Q^h$, forcing
   $[z^{p-1}] Q^h = 0$ whenever $(-5/p) = -1$.
2. A 2nd-order hypergeometric ODE identity in $\mathbb{F}_p[X]$ showing that
   $T_h(X) := [z^{p-1}] (1 - 2z^2 + X z^4)^h$ equals
   $(-2)^h \cdot (1 \text{ or } 1 - 2X) \cdot G_p(4X(1-X))$. Evaluating at $X = A$ (where
   $4A(1-A) = -1/4$ and $(1 - 2A)^2 = 5/4 \neq 0$) forces $G_p(-1/4) = 0$.
-/

@[expose] public section

namespace Oeis179524Conj3

open Polynomial Finset

/-! ### Part 1: The quadratic ring $R[\sqrt{5}]$ -/

/-- Elements of the quadratic extension $R[\sqrt{5}]$ represented as pairs `(re, im)` with
$\sqrt{5}^2 = 5$. -/
@[ext]
structure Quad5 (R : Type*) where
  re : R
  im : R
  deriving DecidableEq

namespace Quad5

section Ring

variable {R : Type*} [CommRing R]

instance : Zero (Quad5 R) := ⟨⟨0, 0⟩⟩
instance : One (Quad5 R) := ⟨⟨1, 0⟩⟩
instance : Add (Quad5 R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (Quad5 R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (Quad5 R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (Quad5 R) :=
  ⟨fun a b => ⟨a.re * b.re + 5 * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (Quad5 R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (Quad5 R) := ⟨fun n => ⟨n, 0⟩⟩

@[simp] lemma zero_re : (0 : Quad5 R).re = 0 := rfl
@[simp] lemma zero_im : (0 : Quad5 R).im = 0 := rfl
@[simp] lemma one_re : (1 : Quad5 R).re = 1 := rfl
@[simp] lemma one_im : (1 : Quad5 R).im = 0 := rfl
@[simp] lemma add_re (a b : Quad5 R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : Quad5 R) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : Quad5 R) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : Quad5 R) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : Quad5 R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : Quad5 R) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : Quad5 R) : (a * b).re = a.re * b.re + 5 * a.im * b.im := rfl
@[simp] lemma mul_im (a b : Quad5 R) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : Quad5 R).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : Quad5 R).im = 0 := rfl
@[simp] lemma intCast_re (n : ℤ) : (n : Quad5 R).re = n := rfl
@[simp] lemma intCast_im (n : ℤ) : (n : Quad5 R).im = 0 := rfl

instance : CommRing (Quad5 R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  add_comm a b := by ext <;> simp [add_comm]
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

@[simp] lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : Quad5 R).re = OfNat.ofNat n := rfl
@[simp] lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (no_index (OfNat.ofNat n) : Quad5 R).im = 0 := rfl

/-- Canonical ring homomorphism $R \to R[\sqrt{5}]$. -/
def toQuad (R : Type*) [CommRing R] : R →+* Quad5 R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma toQuad_re (r : R) : (toQuad R r).re = r := rfl
@[simp] lemma toQuad_im (r : R) : (toQuad R r).im = 0 := rfl

lemma toQuad_injective : Function.Injective (toQuad R) := by
  intro a b h
  exact congrArg Quad5.re h

end Ring

lemma charP_quad5 (p : ℕ) : CharP (Quad5 (ZMod p)) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : (n : ZMod p) = 0 := by
      have := congrArg Quad5.re hn
      simpa using this
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    ext
    · simp [(ZMod.natCast_eq_zero_iff n p).mpr hdvd]
    · simp

end Quad5

/-! ### Part 2: Polynomial congruence modulo $X^m$ and polynomial inversion -/

/-- Two polynomials are congruent modulo $X^m$ if their coefficients agree for all $k < m$. -/
def ModX (m : ℕ) {R : Type*} [CommRing R] (P Q : Polynomial R) : Prop :=
  ∀ k < m, P.coeff k = Q.coeff k

private lemma modX_refl {R : Type*} [CommRing R] (m : ℕ) (P : Polynomial R) : ModX m P P :=
  fun _ _ => rfl

private lemma modX_symm {R : Type*} [CommRing R] {m : ℕ} {P Q : Polynomial R}
    (h : ModX m P Q) : ModX m Q P :=
  fun k hk => (h k hk).symm

private lemma modX_trans {R : Type*} [CommRing R] {m : ℕ} {P Q S : Polynomial R}
    (h1 : ModX m P Q) (h2 : ModX m Q S) : ModX m P S :=
  fun k hk => (h1 k hk).trans (h2 k hk)

private lemma modX_mono {R : Type*} [CommRing R] {m n : ℕ} (hmn : m ≤ n) {P Q : Polynomial R}
    (h : ModX n P Q) : ModX m P Q :=
  fun k hk => h k (lt_of_lt_of_le hk hmn)

private lemma modX_add {R : Type*} [CommRing R] {m : ℕ} {P1 P2 Q1 Q2 : Polynomial R}
    (h1 : ModX m P1 Q1) (h2 : ModX m P2 Q2) : ModX m (P1 + P2) (Q1 + Q2) := by
  intro k hk
  rw [coeff_add, coeff_add, h1 k hk, h2 k hk]

private lemma modX_mul {R : Type*} [CommRing R] {m : ℕ} {P1 P2 Q1 Q2 : Polynomial R}
    (h1 : ModX m P1 Q1) (h2 : ModX m P2 Q2) : ModX m (P1 * P2) (Q1 * Q2) := by
  intro k hk
  rw [coeff_mul, coeff_mul]
  refine Finset.sum_congr rfl fun x hx => ?_
  have hsum := Finset.mem_antidiagonal.mp hx
  rw [h1 x.1 (by omega), h2 x.2 (by omega)]

private lemma modX_pow {R : Type*} [CommRing R] {m : ℕ} {P Q : Polynomial R}
    (h : ModX m P Q) (n : ℕ) : ModX m (P ^ n) (Q ^ n) := by
  induction n with
  | zero => exact modX_refl m 1
  | succ n ih =>
    rw [pow_succ, pow_succ]
    exact modX_mul ih h

private lemma modX_derivative {R : Type*} [CommRing R] {m : ℕ} {P Q : Polynomial R}
    (h : ModX (m + 1) P Q) : ModX m (derivative P) (derivative Q) := by
  intro k hk
  rw [coeff_derivative, coeff_derivative, h (k + 1) (by omega)]

/-- Recursive coefficients of the inverse of a polynomial $D$ with $D(0) = 1$. -/
private noncomputable def polyInvCoeff {R : Type*} [CommRing R] (D : Polynomial R) : ℕ → R
  | 0 => 1
  | k + 1 => - ∑ j ∈ (Finset.range (k + 1)).attach, D.coeff (k + 1 - j.1) * polyInvCoeff D j.1
decreasing_by
  exact Finset.mem_range.mp j.2

private lemma polyInvCoeff_zero {R : Type*} [CommRing R] (D : Polynomial R) :
    polyInvCoeff D 0 = 1 := by
  simp [polyInvCoeff]

private lemma polyInvCoeff_succ {R : Type*} [CommRing R] (D : Polynomial R) (k : ℕ) :
    polyInvCoeff D (k + 1) = - ∑ j ∈ Finset.range (k + 1), D.coeff (k + 1 - j) * polyInvCoeff D j := by
  rw [polyInvCoeff]
  congr 1
  exact Finset.sum_attach (Finset.range (k + 1)) (fun j => D.coeff (k + 1 - j) * polyInvCoeff D j)

/-- Truncated inverse of $D$ modulo $X^m$. -/
private noncomputable def polyInvMod {R : Type*} [CommRing R] (D : Polynomial R) (m : ℕ) :
    Polynomial R :=
  ∑ j ∈ Finset.range m, C (polyInvCoeff D j) * X ^ j

private lemma coeff_polyInvMod {R : Type*} [CommRing R] (D : Polynomial R) (m k : ℕ) :
    (polyInvMod D m).coeff k = if k < m then polyInvCoeff D k else 0 := by
  unfold polyInvMod
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range m,
      (C (polyInvCoeff D j) * X ^ j).coeff k = if j = k then polyInvCoeff D k else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range m) k]
  simp [Finset.mem_range]

private lemma mul_polyInvMod {R : Type*} [CommRing R] (D : Polynomial R) (hD0 : D.coeff 0 = 1)
    (m : ℕ) : ModX m (D * polyInvMod D m) 1 := by
  intro k hk
  rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D.coeff i * (polyInvMod D m).coeff j)]
  cases k with
  | zero =>
    simp [hD0, coeff_polyInvMod, hk, polyInvCoeff_zero]
  | succ k =>
    rw [coeff_one, if_neg (Nat.succ_ne_zero k)]
    rw [Finset.sum_range_succ']
    simp only [Nat.sub_zero, hD0, one_mul, coeff_polyInvMod, hk, ↓reduceIte, polyInvCoeff_succ]
    have hsum : ∑ i ∈ Finset.range (k + 1),
        D.coeff (i + 1) * (if k + 1 - (i + 1) < m then polyInvCoeff D (k + 1 - (i + 1)) else 0) =
        ∑ j ∈ Finset.range (k + 1), D.coeff (k + 1 - j) * polyInvCoeff D j := by
      rw [← Finset.sum_range_reflect (fun j => D.coeff (k + 1 - j) * polyInvCoeff D j) (k + 1)]
      refine Finset.sum_congr rfl fun i hi => ?_
      have hik : i < k + 1 := Finset.mem_range.mp hi
      have h1 : k + 1 - (i + 1) = k + 1 - 1 - i := by omega
      have h2 : k + 1 - (k + 1 - 1 - i) = i + 1 := by omega
      rw [h1, if_pos (by omega), h2]
    rw [hsum, add_neg_cancel]

/-- Over a commutative ring of characteristic $p$, if $P(0) = 1$, then $P^p \equiv 1 \pmod{X^p}$. -/
private lemma pow_p_modX_one {R : Type*} [CommRing R] (p : ℕ) [Fact p.Prime] [CharP R p]
    (P : Polynomial R) (hP0 : P.coeff 0 = 1) : ModX p (P ^ p) 1 := by
  have hsplit : P = 1 + X * P.divX := by
    have h := Polynomial.X_mul_divX_add P
    rw [hP0, map_one] at h
    linear_combination h.symm
  have hpow : P ^ p = 1 + X ^ p * P.divX ^ p := by
    conv_lhs => rw [hsplit]
    rw [add_pow_char, one_pow, mul_pow]
  intro k hk
  rw [hpow, coeff_add, coeff_X_pow_mul']
  simp [show ¬ p ≤ k by omega]

/-- Uniqueness of square root modulo $X^m$ when $2$ is a unit and constant terms are $1$. -/
private lemma modX_of_sq_modX {R : Type*} [CommRing R] {m : ℕ} (h2 : IsUnit (2 : R))
    {U V : Polynomial R} (hU0 : U.coeff 0 = 1) (hV0 : V.coeff 0 = 1)
    (hsq : ModX m (U ^ 2) (V ^ 2)) : ModX m U V := by
  intro k hk
  induction k using Nat.strong_induction_on with
  | h k ih =>
    cases k with
    | zero => rw [hU0, hV0]
    | succ k =>
      have hcoef := hsq (k + 1) hk
      rw [sq, sq, coeff_mul, coeff_mul,
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => U.coeff i * U.coeff j),
        Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => V.coeff i * V.coeff j)] at hcoef
      rw [Finset.sum_range_succ, Finset.sum_range_succ', Finset.sum_range_succ, Finset.sum_range_succ'] at hcoef
      have hmid : ∑ x ∈ Finset.range k, U.coeff (x + 1) * U.coeff (k + 1 - (x + 1)) =
          ∑ x ∈ Finset.range k, V.coeff (x + 1) * V.coeff (k + 1 - (x + 1)) := by
        refine Finset.sum_congr rfl fun x hx => ?_
        have hxk : x < k := Finset.mem_range.mp hx
        rw [ih (x + 1) (by omega) (by omega), ih (k + 1 - (x + 1)) (by omega) (by omega)]
      simp only [Nat.sub_self, Nat.sub_zero, hU0, hV0, one_mul, mul_one, hmid] at hcoef
      apply h2.mul_left_cancel
      linear_combination hcoef

/-! ### Part 3: Degree-5 CM endomorphism over `Quad5 (ZMod p)` -/

/-- Integer form of the degree-5 CM identity in `(Quad5 ℤ)[X]`:
$W^2 Q = 100 D^4 + 40 N^2 D^2 + (2 + \sqrt{5}) N^4$ with $W = N'D - ND'$. -/
private lemma cm_identity_int :
    let QZ : Polynomial (Quad5 ℤ) := 4 - 8 * X ^ 2 + C ⟨2, 1⟩ * X ^ 4
    let NZ : Polynomial (Quad5 ℤ) := 20 * X + C ⟨-10, -10⟩ * X ^ 3 + C ⟨5, 2⟩ * X ^ 5
    let DZ : Polynomial (Quad5 ℤ) := 4 + C ⟨-10, -2⟩ * X ^ 2 + C ⟨5, 2⟩ * X ^ 4
    let WZ : Polynomial (Quad5 ℤ) := derivative NZ * DZ - NZ * derivative DZ
    WZ ^ 2 * QZ = 100 * DZ ^ 4 + 40 * NZ ^ 2 * DZ ^ 2 + C ⟨2, 1⟩ * NZ ^ 4 := by
  intro QZ NZ DZ WZ
  let sZ : Quad5 ℤ := ⟨0, 1⟩
  have hC : ∀ a b : ℤ, (C (⟨a, b⟩ : Quad5 ℤ)) = (a : Polynomial (Quad5 ℤ)) + (b : Polynomial (Quad5 ℤ)) * C sZ := by
    intro a b
    have : (⟨a, b⟩ : Quad5 ℤ) = (a : Quad5 ℤ) + (b : Quad5 ℤ) * sZ := by ext <;> simp [sZ]
    rw [this, map_add, map_mul, map_intCast, map_intCast]
  have hY : ∀ k : ℕ, (X : Polynomial (Quad5 ℤ)) ^ (2 * k) = (X ^ 2) ^ k := fun k => by
    rw [← pow_mul]
  set S : Polynomial (Quad5 ℤ) := C sZ
  set Y : Polynomial (Quad5 ℤ) := X ^ 2
  have hsZ2 : S ^ 2 = 5 := by
    dsimp only [S]
    rw [← map_pow]
    have : sZ ^ 2 = 5 := by ext <;> simp [sZ, sq]
    rw [this, map_ofNat]
  have hQZ' : QZ = 4 - 8 * Y + (2 + S) * Y ^ 2 := by
    dsimp only [QZ, S, Y]; rw [hC 2 1]; push_cast; ring
  have hNZ' : NZ = X * (20 + (-10 - 10 * S) * Y + (5 + 2 * S) * Y ^ 2) := by
    dsimp only [NZ, S, Y]; rw [hC (-10) (-10), hC 5 2]; push_cast; ring
  have hDZ' : DZ = 4 + (-10 - 2 * S) * Y + (5 + 2 * S) * Y ^ 2 := by
    dsimp only [DZ, S, Y]; rw [hC (-10) (-2), hC 5 2]; push_cast; ring
  have hDNZ : derivative NZ = 20 + (-30 - 30 * S) * Y + (25 + 10 * S) * Y ^ 2 := by
    dsimp only [NZ]
    rw [hC (-10) (-10), hC 5 2]
    simp only [derivative_add, derivative_mul, derivative_X, derivative_pow,
      derivative_ofNat, derivative_intCast, zero_mul, zero_add, mul_one]
    push_cast; dsimp only [S, Y]
    simp only [derivative_C, map_ofNat]
    ring
  have hDDZ : derivative DZ = X * ((-20 - 4 * S) + (20 + 8 * S) * Y) := by
    dsimp only [DZ]
    rw [hC (-10) (-2), hC 5 2]
    simp only [derivative_add, derivative_ofNat, derivative_mul, derivative_pow,
      derivative_X, derivative_intCast, zero_add, zero_mul, mul_one]
    push_cast; dsimp only [S, Y]
    simp only [derivative_C, map_ofNat]
    ring
  have hWZ : WZ = 80 + (80 - 80 * S) * Y + (40 * S) * Y ^ 2 +
      (-60 - 20 * S) * Y ^ 3 + (45 + 20 * S) * Y ^ 4 := by
    dsimp only [WZ]
    rw [hDNZ, hDDZ, hNZ', hDZ']
    have hX2 : X * X = Y := by dsimp only [Y]; ring
    have hstep : ∀ {R : Type} [CommRing R] (s y : R), s ^ 2 = 5 →
        (20 + (-30 - 30 * s) * y + (25 + 10 * s) * y ^ 2) * (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) -
        y * (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) * ((-20 - 4 * s) + (20 + 8 * s) * y) =
        80 + (80 - 80 * s) * y + (40 * s) * y ^ 2 + (-60 - 20 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4 := by
      intro R _ s y hs
      linear_combination (20 * y ^ 2 + 8 * y ^ 3 + 4 * y ^ 4) * hs
    rw [show X * (20 + (-10 - 10 * S) * Y + (5 + 2 * S) * Y ^ 2) *
        (X * (-20 - 4 * S + (20 + 8 * S) * Y)) =
        (X * X) * (20 + (-10 - 10 * S) * Y + (5 + 2 * S) * Y ^ 2) *
        (-20 - 4 * S + (20 + 8 * S) * Y) by ring, hX2]
    exact hstep S Y hsZ2
  have hmain : ∀ {R : Type} [CommRing R] (s y : R), s ^ 2 = 5 →
      (80 + (80 - 80 * s) * y + (40 * s) * y ^ 2 + (-60 - 20 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4) ^ 2 *
        (4 - 8 * y + (2 + s) * y ^ 2) =
      100 * (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 +
        40 * y * (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 *
          (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 +
        (2 + s) * y ^ 2 * (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 := by
    intro R _ s y hs
    have hN2 : (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 =
        400 + (-400 - 400 * s) * y + (800 + 280 * s) * y ^ 2 +
          (-300 - 140 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4 := by
      linear_combination (100 * y ^ 2 - 40 * y ^ 3 + 4 * y ^ 4) * hs
    have hD2 : (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2 =
        16 + (-80 - 16 * s) * y + (160 + 56 * s) * y ^ 2 +
          (-140 - 60 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4 := by
      linear_combination (4 * y ^ 2 - 8 * y ^ 3 + 4 * y ^ 4) * hs
    have hW2 : (80 + (80 - 80 * s) * y + (40 * s) * y ^ 2 +
        (-60 - 20 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4) ^ 2 =
        6400 + (12800 - 12800 * s) * y + (38400 - 6400 * s) * y ^ 2 +
          (-41600 + 3200 * s) * y ^ 3 + (21600 + 9600 * s) * y ^ 4 +
          (-16800 - 8800 * s) * y ^ 5 + (13600 + 6000 * s) * y ^ 6 +
          (-9400 - 4200 * s) * y ^ 7 + (4025 + 1800 * s) * y ^ 8 := by
      linear_combination (6400 * y ^ 2 - 6400 * y ^ 3 + 4800 * y ^ 4 - 4800 * y ^ 5 +
        2000 * y ^ 6 - 800 * y ^ 7 + 400 * y ^ 8) * hs
    have hN4 : (400 + (-400 - 400 * s) * y + (800 + 280 * s) * y ^ 2 +
        (-300 - 140 * s) * y ^ 3 + (45 + 20 * s) * y ^ 4) ^ 2 =
        160000 + (-320000 - 320000 * s) * y + (1600000 + 544000 * s) * y ^ 2 +
          (-2000000 - 976000 * s) * y ^ 3 + (1868000 + 816000 * s) * y ^ 4 +
          (-988000 - 444000 * s) * y ^ 5 + (316000 + 141200 * s) * y ^ 6 +
          (-55000 - 24600 * s) * y ^ 7 + (4025 + 1800 * s) * y ^ 8 := by
      linear_combination (160000 * y ^ 2 - 224000 * y ^ 3 + 190400 * y ^ 4 - 94400 * y ^ 5 +
        30800 * y ^ 6 - 5600 * y ^ 7 + 400 * y ^ 8) * hs
    rw [show (4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 =
        ((4 + (-10 - 2 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2) ^ 2 by ring,
      show (20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 4 =
        ((20 + (-10 - 10 * s) * y + (5 + 2 * s) * y ^ 2) ^ 2) ^ 2 by ring,
      hW2, hN2, hD2, hN4]
    linear_combination (-25600 * y ^ 2 + 230400 * y ^ 3 + 19200 * y ^ 4 + 38400 * y ^ 5 -
      72000 * y ^ 6 + 70400 * y ^ 7 - 15200 * y ^ 8 + 4400 * y ^ 9) * hs
  rw [hWZ, hQZ', hDZ', hNZ', hC 2 1]
  have hX2 : X ^ 2 = Y := rfl
  have hX4 : X ^ 4 = Y ^ 2 := by dsimp only [Y]; ring
  rw [mul_pow, mul_pow, hX2, hX4]
  push_cast
  have := hmain S Y hsZ2
  linear_combination this

/-- The degree-5 CM identity over `Quad5 (ZMod p)`:
$(N'D - ND')^2 Q = D^4 + 10 N^2 D^2 + 25 A N^4$. -/
private lemma cm_identity (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5) :
    let inv4 : ZMod p := (4 : ZMod p)⁻¹
    let inv2 : ZMod p := (2 : ZMod p)⁻¹
    let inv20 : ZMod p := (20 : ZMod p)⁻¹
    let A : Quad5 (ZMod p) := ⟨2 * inv4, inv4⟩
    let Q : Polynomial (Quad5 (ZMod p)) := 1 - 2 * X ^ 2 + C A * X ^ 4
    let c1 : Quad5 (ZMod p) := ⟨-inv2, -inv2⟩
    let c2 : Quad5 (ZMod p) := ⟨5 * inv20, 2 * inv20⟩
    let d1 : Quad5 (ZMod p) := ⟨-5 * inv2, -inv2⟩
    let d2 : Quad5 (ZMod p) := ⟨5 * inv4, 2 * inv4⟩
    let N : Polynomial (Quad5 (ZMod p)) := X + C c1 * X ^ 3 + C c2 * X ^ 5
    let D : Polynomial (Quad5 (ZMod p)) := 1 + C d1 * X ^ 2 + C d2 * X ^ 4
    let W : Polynomial (Quad5 (ZMod p)) := derivative N * D - N * derivative D
    W ^ 2 * Q = D ^ 4 + 10 * N ^ 2 * D ^ 2 + C (25 * A) * N ^ 4 := by
  intro inv4 inv2 inv20 A Q c1 c2 d1 d2 N D W
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hdvd)
  have h20ne : (20 : ZMod p) ≠ 0 := by
    have h20 : (20 : ZMod p) = 2 * 2 * 5 := by norm_num
    rw [h20]; exact mul_ne_zero (mul_ne_zero h2ne h2ne) h5ne
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  have h4inv : (4 : ZMod p) * inv4 = 1 := mul_inv_cancel₀ (by
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4]; exact mul_ne_zero h2ne h2ne)
  have h20inv : (20 : ZMod p) * inv20 = 1 := mul_inv_cancel₀ h20ne
  -- Clear denominators using integer polynomials over Quad5 ℤ!
  -- Q_int = 4 - 8*X^2 + (2+s)*X^4  (= 4*Q)
  -- N_int = 20*X - 10*(1+s)*X^3 + (5+2s)*X^5  (= 20*N)
  -- D_int = 4 - 2*(5+s)*X^2 + (5+2s)*X^4  (= 4*D)
  -- W_int = N_int'*D_int - N_int*D_int'  (= 80*W)
  -- Identity in (Quad5 ℤ)[X]:
  --   W_int^2 * Q_int = 100 * D_int^4 + 40 * N_int^2 * D_int^2 + (2+s) * N_int^4
  let fZ : Quad5 ℤ →+* Quad5 (ZMod p) :=
    { toFun := fun z => ⟨(z.re : ZMod p), (z.im : ZMod p)⟩
      map_one' := by ext <;> simp
      map_mul' := fun x y => by ext <;> simp
      map_zero' := by ext <;> simp
      map_add' := fun x y => by ext <;> simp }
  let sZ : Quad5 ℤ := ⟨0, 1⟩
  let QZ : Polynomial (Quad5 ℤ) := 4 - 8 * X ^ 2 + C ⟨2, 1⟩ * X ^ 4
  let NZ : Polynomial (Quad5 ℤ) := 20 * X + C ⟨-10, -10⟩ * X ^ 3 + C ⟨5, 2⟩ * X ^ 5
  let DZ : Polynomial (Quad5 ℤ) := 4 + C ⟨-10, -2⟩ * X ^ 2 + C ⟨5, 2⟩ * X ^ 4
  let WZ : Polynomial (Quad5 ℤ) := derivative NZ * DZ - NZ * derivative DZ
  have hZ_id : WZ ^ 2 * QZ = 100 * DZ ^ 4 + 40 * NZ ^ 2 * DZ ^ 2 + C ⟨2, 1⟩ * NZ ^ 4 :=
    cm_identity_int
  -- Map hZ_id from (Quad5 ℤ)[X] to (Quad5 (ZMod p))[X] via fZ!
  have hmap_Q : QZ.map fZ = 4 * Q := by
    simp only [QZ, Q, Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul,
      Polynomial.map_ofNat, Polynomial.map_pow, Polynomial.map_X, map_C]
    have h4A : (4 : Quad5 (ZMod p)) * A = fZ ⟨2, 1⟩ := by
      ext
      · simp only [A, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination 2 * h4inv
      · simp only [A, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_one]
        exact h4inv
    rw [← h4A, map_mul, map_ofNat]
    ring
  have hmap_N : NZ.map fZ = 20 * N := by
    simp only [NZ, N, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, map_C]
    have h20c1 : (20 : Quad5 (ZMod p)) * c1 = fZ ⟨-10, -10⟩ := by
      ext <;> simp only [c1, fZ, Quad5.mul_re, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im,
        zero_mul, add_zero, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg,
        Int.cast_ofNat] <;> linear_combination -10 * h2inv
    have h20c2 : (20 : Quad5 (ZMod p)) * c2 = fZ ⟨5, 2⟩ := by
      ext
      · simp only [c2, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination 5 * h20inv
      · simp only [c2, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination 2 * h20inv
    rw [← h20c1, ← h20c2, map_mul, map_mul, map_ofNat]
    ring
  have hmap_D : DZ.map fZ = 4 * D := by
    simp only [DZ, D, Polynomial.map_add, Polynomial.map_mul, Polynomial.map_ofNat,
      Polynomial.map_pow, Polynomial.map_X, map_C]
    have h4d1 : (4 : Quad5 (ZMod p)) * d1 = fZ ⟨-10, -2⟩ := by
      ext
      · simp only [d1, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg, Int.cast_ofNat]
        linear_combination -10 * h2inv
      · simp only [d1, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_neg, Int.cast_ofNat]
        linear_combination -2 * h2inv
    have h4d2 : (4 : Quad5 (ZMod p)) * d2 = fZ ⟨5, 2⟩ := by
      ext
      · simp only [d2, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination 5 * h4inv
      · simp only [d2, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
          RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
        linear_combination 2 * h4inv
    rw [← h4d1, ← h4d2, map_mul, map_mul, map_ofNat]
    ring
  have hmap_dN : (derivative NZ).map fZ = 20 * derivative N := by
    rw [← derivative_map, hmap_N, derivative_mul, derivative_ofNat, zero_mul, zero_add]
  have hmap_dD : (derivative DZ).map fZ = 4 * derivative D := by
    rw [← derivative_map, hmap_D, derivative_mul, derivative_ofNat, zero_mul, zero_add]
  have hmap_W : WZ.map fZ = 80 * W := by
    simp only [WZ, W, Polynomial.map_sub, Polynomial.map_mul, hmap_dN, hmap_dD, hmap_N, hmap_D]
    ring
  have hmapped := congrArg (Polynomial.map fZ) hZ_id
  simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_ofNat,
    map_C, hmap_W, hmap_Q, hmap_D, hmap_N] at hmapped
  have h4A : fZ ⟨2, 1⟩ = 4 * A := by
    ext
    · simp only [A, fZ, Quad5.mul_re, Quad5.ofNat_re, Quad5.ofNat_im,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_ofNat]
      linear_combination -2 * h4inv
    · simp only [A, fZ, Quad5.mul_im, Quad5.ofNat_re, Quad5.ofNat_im, zero_mul, add_zero,
        RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, Int.cast_one]
      exact h4inv.symm
  rw [h4A, map_mul, map_ofNat] at hmapped
  have h25600_unit : IsUnit (25600 : Polynomial (Quad5 (ZMod p))) := by
    have h20u : IsUnit (20 : Quad5 (ZMod p)) :=
      isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv20, by ext <;> simp [h20inv]⟩
    have h4u : IsUnit (4 : Quad5 (ZMod p)) :=
      isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv4, by ext <;> simp [h4inv]⟩
    have hC : IsUnit (C ((20 : Quad5 (ZMod p)) ^ 2 * 4 ^ 3)) :=
      ((h20u.pow 2).mul (h4u.pow 3)).map C
    convert hC using 1
    simp only [map_mul, map_pow, map_ofNat]; norm_num
  apply h25600_unit.mul_left_cancel
  have h25A : C (25 * A) = 25 * C A := by rw [map_mul, map_ofNat]
  rw [h25A]
  linear_combination hmapped

/-- Even coefficients of powers of $1 + 10X^2 + 25AX^4$ are $(-5)^k$ times those of
$1 - 2X^2 + AX^4$. -/
private lemma coeff_scaled_quartic_pow (p : ℕ) (A : Quad5 (ZMod p)) :
    let Q : Polynomial (Quad5 (ZMod p)) := 1 - 2 * X ^ 2 + C A * X ^ 4
    let Q5 : Polynomial (Quad5 (ZMod p)) := 1 + 10 * X ^ 2 + C (25 * A) * X ^ 4
    ∀ n k : ℕ, (Q5 ^ n).coeff (2 * k) =
      Quad5.toQuad (ZMod p) ((-5 : ZMod p) ^ k) * (Q ^ n).coeff (2 * k) := by
  intro Q Q5 n
  induction n with
  | zero =>
    intro k
    cases k with
    | zero => simp
    | succ k => simp [coeff_one, show 2 * (k + 1) ≠ 0 by omega]
  | succ n ih =>
    intro k
    rw [pow_succ, pow_succ]
    have hQ5_rew : Q5 = 1 + C (10 : Quad5 (ZMod p)) * X ^ 2 + C (25 * A) * X ^ 4 := by
      unfold Q5; simp [map_ofNat]
    have hQ_rew : Q = 1 + C (-2 : Quad5 (ZMod p)) * X ^ 2 + C A * X ^ 4 := by
      unfold Q; simp [map_neg, map_ofNat]; ring
    nth_rw 2 [hQ5_rew]
    nth_rw 2 [hQ_rew]
    simp only [mul_add, mul_one, coeff_add]
    have hcm : ∀ (P : Polynomial (Quad5 (ZMod p))) (c : Quad5 (ZMod p)) (r m : ℕ),
        (P * (C c * X ^ r)).coeff m = if r ≤ m then c * P.coeff (m - r) else 0 := by
      intro P c r m
      rw [show P * (C c * X ^ r) = C c * (X ^ r * P) by ring, coeff_C_mul, coeff_X_pow_mul']
      split_ifs <;> ring
    rw [hcm, hcm, hcm, hcm, ih k]
    rcases k with _ | _ | k
    · simp
    · simp only [show 2 ≤ 2 * 1 by omega, show ¬ (4 ≤ 2 * 1) by omega, ↓reduceIte,
        show 2 * 1 - 2 = 2 * 0 by omega, ih 0, pow_zero, add_zero, map_one, one_mul]
      have h10 : (10 : Quad5 (ZMod p)) = Quad5.toQuad (ZMod p) (-5) * (-2) := by
        (ext <;> simp); ring
      rw [h10]; ring
    · simp only [show 2 ≤ 2 * (k + 2) by omega, show 4 ≤ 2 * (k + 2) by omega, ↓reduceIte,
        show 2 * (k + 2) - 2 = 2 * (k + 1) by omega, show 2 * (k + 2) - 4 = 2 * k by omega,
        ih (k + 1), ih k]
      have h10 : (10 : Quad5 (ZMod p)) = Quad5.toQuad (ZMod p) (-5) * (-2) := by
        (ext <;> simp); ring
      have h25 : (25 : Quad5 (ZMod p)) * A = (Quad5.toQuad (ZMod p) (-5)) ^ 2 * A := by
        have h52 : (Quad5.toQuad (ZMod p) (-5)) ^ 2 = 25 := by (ext <;> simp [sq]); ring
        rw [h52]
      rw [h10, h25]
      simp only [map_pow, map_mul, pow_succ]
      ring

/-- Exact Cartier-vanishing theorem: for any prime $p$ with $p \neq 2$, $p \neq 5$, and
$(-5 : \text{ZMod } p)^{p/2} = -1$, the $(p-1)$-th coefficient of
$(1 - 2 X^2 + A X^4)^{p/2}$ vanishes in `Quad5 (ZMod p)`, where $A = (2 + \sqrt{5})/4$. -/
lemma cartier_coeff_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp5 : p ≠ 5)
    (hleg : (-5 : ZMod p) ^ (p / 2) = -1) :
    let inv4 : ZMod p := (4 : ZMod p)⁻¹
    let A : Quad5 (ZMod p) := ⟨2 * inv4, inv4⟩
    let Q : Polynomial (Quad5 (ZMod p)) := 1 - 2 * X ^ 2 + C A * X ^ 4
    (Q ^ (p / 2)).coeff (p - 1) = 0 := by
  intro inv4 A Q
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  have : CharP (Quad5 (ZMod p)) p := Quad5.charP_quad5 p
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp hdvd)
  have h20ne : (20 : ZMod p) ≠ 0 := by
    have h20 : (20 : ZMod p) = 2 * 2 * 5 := by norm_num
    rw [h20]; exact mul_ne_zero (mul_ne_zero h2ne h2ne) h5ne
  set inv2 : ZMod p := (2 : ZMod p)⁻¹
  set inv20 : ZMod p := (20 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  have h4inv : (4 : ZMod p) * inv4 = 1 := mul_inv_cancel₀ (by
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4]; exact mul_ne_zero h2ne h2ne)
  have h20inv : (20 : ZMod p) * inv20 = 1 := mul_inv_cancel₀ h20ne
  have h2unit : IsUnit (2 : Quad5 (ZMod p)) := by
    refine isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) inv2, ?_⟩
    ext <;> simp [h2inv]
  -- Define the degree-5 endomorphism N(X), D(X) over Quad5 (ZMod p)
  -- c1 = -(1 + s)/2, c2 = (5 + 2s)/20, d1 = -(5 + s)/2, d2 = (5 + 2s)/4
  let c1 : Quad5 (ZMod p) := ⟨-inv2, -inv2⟩
  let c2 : Quad5 (ZMod p) := ⟨5 * inv20, 2 * inv20⟩
  let d1 : Quad5 (ZMod p) := ⟨-5 * inv2, -inv2⟩
  let d2 : Quad5 (ZMod p) := ⟨5 * inv4, 2 * inv4⟩
  let N : Polynomial (Quad5 (ZMod p)) := X + C c1 * X ^ 3 + C c2 * X ^ 5
  let D : Polynomial (Quad5 (ZMod p)) := 1 + C d1 * X ^ 2 + C d2 * X ^ 4
  let W : Polynomial (Quad5 (ZMod p)) := derivative N * D - N * derivative D
  let Q5 : Polynomial (Quad5 (ZMod p)) := 1 + 10 * X ^ 2 + C (25 * A) * X ^ 4
  -- Step 1: Exact degree-20 CM polynomial identity W^2 * Q = D^4 + 10*N^2*D^2 + 25*A*N^4!
  have hCM : W ^ 2 * Q = D ^ 4 + 10 * N ^ 2 * D ^ 2 + C (25 * A) * N ^ 4 :=
    cm_identity p hp2 hp5
  -- Step 2: Construct g = N * polyInvMod D (p + 1) and show (g')^2 * Q ≡ Q5.comp g (mod X^p)
  have hD0 : D.coeff 0 = 1 := by
    simp [D, coeff_X_pow]
  set invD := polyInvMod D (p + 1)
  have hDinv : ModX (p + 1) (D * invD) 1 := mul_polyInvMod D hD0 (p + 1)
  set g := N * invD
  have hDg : ModX (p + 1) (D * g) N := by
    have h1 : D * g = (D * invD) * N := by simp only [g]; ring
    rw [h1]
    simpa [one_mul] using modX_mul hDinv (modX_refl (p + 1) N)
  have hDg_deriv : ModX p (D * derivative g + derivative D * g) (derivative N) := by
    have h1 := modX_derivative hDg
    rwa [derivative_mul, add_comm] at h1
  have hW_mod : ModX p (D ^ 2 * derivative g) W := by
    have h1 : ModX p (D * (D * derivative g + derivative D * g)) (D * derivative N) :=
      modX_mul (modX_refl p D) hDg_deriv
    have h2 : ModX p (derivative D * (D * g)) (derivative D * N) :=
      modX_mul (modX_refl p (derivative D)) (modX_mono (by omega) hDg)
    intro k hk
    have hk1 := h1 k hk
    have hk2 := h2 k hk
    have hsub : D ^ 2 * derivative g = D * (D * derivative g + derivative D * g) - derivative D * (D * g) := by
      ring
    have hsubW : W = D * derivative N - derivative D * N := by simp only [W]; ring
    rw [hsub, hsubW, coeff_sub, coeff_sub, hk1, hk2]
  have hQ5_comp : D ^ 4 * Q5.comp g = D ^ 4 + 10 * (D * g) ^ 2 * D ^ 2 + C (25 * A) * (D * g) ^ 4 := by
    simp only [Q5, add_comp, one_comp, mul_comp, ofNat_comp, pow_comp, X_comp, C_comp]
    ring
  have hD4_eq : ModX p (D ^ 4 * ((derivative g) ^ 2 * Q)) (D ^ 4 * Q5.comp g) := by
    have hL : ModX p (D ^ 4 * ((derivative g) ^ 2 * Q)) (W ^ 2 * Q) := by
      have hrew : D ^ 4 * ((derivative g) ^ 2 * Q) = (D ^ 2 * derivative g) ^ 2 * Q := by ring
      rw [hrew]
      exact modX_mul (modX_pow hW_mod 2) (modX_refl p Q)
    have hR : ModX p (D ^ 4 * Q5.comp g) (D ^ 4 + 10 * N ^ 2 * D ^ 2 + C (25 * A) * N ^ 4) := by
      rw [hQ5_comp]
      have hDg_p := modX_mono (show p ≤ p + 1 by omega) hDg
      exact modX_add
        (modX_add (modX_refl p (D ^ 4))
          (modX_mul (modX_mul (modX_refl p 10) (modX_pow hDg_p 2)) (modX_refl p (D ^ 2))))
        (modX_mul (modX_refl p (C (25 * A))) (modX_pow hDg_p 4))
    rw [← hCM] at hR
    exact modX_trans hL (modX_symm hR)
  have hODE_mod : ModX p ((derivative g) ^ 2 * Q) (Q5.comp g) := by
    have hinv4 : ModX p (invD ^ 4 * D ^ 4) 1 := by
      have h1 : invD ^ 4 * D ^ 4 = (D * invD) ^ 4 := by ring
      rw [h1]
      have h4 := modX_pow (modX_mono (m := p) (by omega) hDinv) 4
      rwa [one_pow] at h4
    have hmul := modX_mul (modX_refl p (invD ^ 4)) hD4_eq
    have hL : ModX p (invD ^ 4 * (D ^ 4 * ((derivative g) ^ 2 * Q))) ((derivative g) ^ 2 * Q) := by
      have hrew : invD ^ 4 * (D ^ 4 * ((derivative g) ^ 2 * Q)) =
          (invD ^ 4 * D ^ 4) * ((derivative g) ^ 2 * Q) := by ring
      rw [hrew]
      simpa [one_mul] using modX_mul hinv4 (modX_refl p ((derivative g) ^ 2 * Q))
    have hR : ModX p (invD ^ 4 * (D ^ 4 * Q5.comp g)) (Q5.comp g) := by
      have hrew : invD ^ 4 * (D ^ 4 * Q5.comp g) = (invD ^ 4 * D ^ 4) * Q5.comp g := by ring
      rw [hrew]
      simpa [one_mul] using modX_mul hinv4 (modX_refl p (Q5.comp g))
    exact modX_trans (modX_symm hL) (modX_trans hmul hR)
  -- Step 3: Deduce (g' * Q5(g)^h)^2 ≡ (Q^h)^2 (mod X^p), hence g' * Q5(g)^h ≡ Q^h (mod X^p)!
  have hp_pos : 0 < p := hp.pos
  have hg0 : g.coeff 0 = 0 := by
    have h1 := hDg 0 (by omega)
    rw [coeff_mul] at h1
    simp only [Finset.Nat.antidiagonal_zero, Finset.sum_singleton, hD0, one_mul] at h1
    have hN0 : N.coeff 0 = 0 := by simp [N, coeff_X_pow]
    rw [h1, hN0]
  have hg1 : g.coeff 1 = 1 := by
    have h1 := hDg 1 (by omega)
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => D.coeff i * g.coeff j)] at h1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
      Nat.sub_zero, Nat.sub_self, hD0, one_mul, hg0, mul_zero, add_zero] at h1
    have hN1 : N.coeff 1 = 1 := by simp [N, coeff_C_mul, coeff_X_pow]
    rw [h1, hN1]
  have hQ0 : Q.coeff 0 = 1 := by simp [Q, coeff_X_pow]
  have hQ5g0 : (Q5.comp g).coeff 0 = 1 := by
    rw [coeff_zero_eq_eval_zero, eval_comp, ← coeff_zero_eq_eval_zero, hg0]
    simp [Q5]
  have hQp : ModX p (Q ^ p) 1 := pow_p_modX_one p Q hQ0
  have hQ5gp : ModX p ((Q5.comp g) ^ p) 1 := pow_p_modX_one p (Q5.comp g) hQ5g0
  have hsq_mod : ModX p ((derivative g * (Q5.comp g) ^ h) ^ 2) ((Q ^ h) ^ 2) := by
    -- Multiply both by Q (which has Q^p ≡ 1, so Q^(2h) is inverse of Q mod X^p)
    have hL1 : ModX p ((derivative g * (Q5.comp g) ^ h) ^ 2 * Q) 1 := by
      have hrew : (derivative g * (Q5.comp g) ^ h) ^ 2 * Q =
          ((derivative g) ^ 2 * Q) * (Q5.comp g) ^ (2 * h) := by rw [mul_pow, ← pow_mul, mul_comm h 2]; ring
      rw [hrew]
      have h1 := modX_mul hODE_mod (modX_refl p ((Q5.comp g) ^ (2 * h)))
      have hpow : Q5.comp g * (Q5.comp g) ^ (2 * h) = (Q5.comp g) ^ p := by
        rw [← pow_succ', h2h]
      rw [hpow] at h1
      exact modX_trans h1 hQ5gp
    have hR1 : ModX p ((Q ^ h) ^ 2 * Q) 1 := by
      have hrew : (Q ^ h) ^ 2 * Q = Q ^ p := by rw [← pow_mul, mul_comm h 2, ← pow_succ, h2h]
      rw [hrew]; exact hQp
    have hLR : ModX p ((derivative g * (Q5.comp g) ^ h) ^ 2 * Q) ((Q ^ h) ^ 2 * Q) :=
      modX_trans hL1 (modX_symm hR1)
    have hmul := modX_mul hLR (modX_refl p (Q ^ (2 * h)))
    have hQinv : ModX p (Q * Q ^ (2 * h)) 1 := by
      rw [← pow_succ', h2h]; exact hQp
    have hL2 : ModX p ((derivative g * (Q5.comp g) ^ h) ^ 2 * Q * Q ^ (2 * h))
        ((derivative g * (Q5.comp g) ^ h) ^ 2) := by
      rw [mul_assoc]
      simpa [mul_one] using modX_mul (modX_refl p _) hQinv
    have hR2 : ModX p ((Q ^ h) ^ 2 * Q * Q ^ (2 * h)) ((Q ^ h) ^ 2) := by
      rw [mul_assoc]
      simpa [mul_one] using modX_mul (modX_refl p _) hQinv
    exact modX_trans (modX_symm hL2) (modX_trans hmul hR2)
  have hCartier_poly : ModX p (derivative g * (Q5.comp g) ^ h) (Q ^ h) := by
    apply modX_of_sq_modX h2unit _ _ hsq_mod
    · rw [coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton, coeff_derivative]
      simp only [Nat.cast_zero, zero_add, mul_one, hg1, one_mul]
      rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hQ5g0, one_pow]
    · rw [coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hQ0, one_pow]
  -- Step 4: Extract coeff (p - 1) from hCartier_poly!
  have hcoeff := hCartier_poly (p - 1) (by omega)
  -- Express (Q5^h).comp g = ∑ j ∈ range (4*h + 1), C ((Q5^h).coeff j) * g^j
  have hdegQ5 : (Q5 ^ h).natDegree ≤ 4 * h := by
    refine le_trans natDegree_pow_le ?_
    have hdeg1 : Q5.natDegree ≤ 4 := by
      unfold Q5
      compute_degree!
    calc h * Q5.natDegree ≤ h * 4 := Nat.mul_le_mul_left h hdeg1
      _ = 4 * h := mul_comm h 4
  have hQ5_expand : (Q5.comp g) ^ h =
      ∑ j ∈ Finset.range (4 * h + 1), C ((Q5 ^ h).coeff j) * g ^ j := by
    rw [← pow_comp]
    conv_lhs => rw [(Q5 ^ h).as_sum_range' (4 * h + 1) (by omega)]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
  rw [hQ5_expand, Finset.mul_sum, finsetSum_coeff] at hcoeff
  have hterm : ∀ j ∈ Finset.range (4 * h + 1),
      (derivative g * (C ((Q5 ^ h).coeff j) * g ^ j)).coeff (p - 1) =
        if j = p - 1 then (Q5 ^ h).coeff (p - 1) else 0 := by
    intro j _
    have hrew : derivative g * (C ((Q5 ^ h).coeff j) * g ^ j) =
        C ((Q5 ^ h).coeff j) * (g ^ j * derivative g) := by ring
    rw [hrew, coeff_C_mul]
    by_cases hjp : j = p - 1
    · subst hjp
      simp only [↓reduceIte]
      -- Show (g^(p-1) * g').coeff (p-1) = 1 since g = X * g.divX and g.divX.coeff 0 = 1
      have hS : g = X * g.divX := by
        have h := Polynomial.X_mul_divX_add g
        rw [hg0, map_zero, add_zero] at h
        exact h.symm
      have hS0 : g.divX.coeff 0 = 1 := by
        have h1 := congrArg (fun P => P.coeff 1) hS
        rw [coeff_X_mul] at h1
        rw [← h1, hg1]
      have hgp : (g ^ (p - 1) * derivative g).coeff (p - 1) = 1 := by
        rw [hS, mul_pow, mul_assoc, coeff_X_pow_mul', if_pos le_rfl, Nat.sub_self,
          coeff_mul, Finset.Nat.antidiagonal_zero, Finset.sum_singleton,
          coeff_zero_eq_eval_zero, eval_pow, ← coeff_zero_eq_eval_zero, hS0,
          one_pow, one_mul, derivative_mul, derivative_X, one_mul, coeff_add]
        simp [hS0]
      rw [hgp, mul_one]
    · simp only [hjp, ↓reduceIte]
      by_cases hlt : j < p - 1
      · -- j + 1 < p, so j + 1 is a unit in ZMod p, and g^j * g' = (j+1)⁻¹ • derivative (g^(j+1))
        have hj1_ne : ((j + 1 : ℕ) : ZMod p) ≠ 0 := by
          intro h0
          have hdvd := (ZMod.natCast_eq_zero_iff (j + 1) p).mp h0
          exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) (by omega) hdvd
        have hj1_unit : IsUnit ((j + 1 : ℕ) : Quad5 (ZMod p)) := by
          refine isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) ((j + 1 : ℕ) : ZMod p)⁻¹, ?_⟩
          ext
          · rw [Quad5.mul_re, Quad5.natCast_re, Quad5.natCast_im, Quad5.toQuad_re,
              Quad5.toQuad_im, Quad5.one_re, mul_zero, add_zero, mul_inv_cancel₀ hj1_ne]
          · simp
        have hderiv : derivative (g ^ (j + 1)) = C ((j + 1 : ℕ) : Quad5 (ZMod p)) * (g ^ j * derivative g) := by
          rw [derivative_pow]; simp; ring
        have hzero : (derivative (g ^ (j + 1))).coeff (p - 1) = 0 := by
          rw [coeff_derivative,
            show ((p - 1 : ℕ) : Quad5 (ZMod p)) + 1 = (p : Quad5 (ZMod p)) by
              exact_mod_cast congrArg (Nat.cast : ℕ → Quad5 (ZMod p)) (show p - 1 + 1 = p by omega),
            CharP.cast_eq_zero (Quad5 (ZMod p)) p, mul_zero]
        rw [hderiv, coeff_C_mul] at hzero
        have hgj : (g ^ j * derivative g).coeff (p - 1) = 0 := by
          apply hj1_unit.mul_left_cancel
          rw [mul_zero]; exact hzero
        rw [hgj, mul_zero]
      · -- j > p - 1: X^j ∣ g^j so coeff (p - 1) = 0!
        have hgt : p - 1 < j := by omega
        have hS : g = X * g.divX := by
          have h := Polynomial.X_mul_divX_add g
          rw [hg0, map_zero, add_zero] at h
          exact h.symm
        rw [hS, mul_pow, mul_assoc, coeff_X_pow_mul', if_neg (by omega), mul_zero]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (4 * h + 1)) (p - 1)] at hcoeff
  simp only [Finset.mem_range, show p - 1 < 4 * h + 1 by omega, ↓reduceIte] at hcoeff
  -- Step 5: Relate (Q5^h).coeff (2*h) = (-5)^h * (Q^h).coeff (2*h)!
  have hQ5_coeff : (Q5 ^ h).coeff (p - 1) =
      Quad5.toQuad (ZMod p) ((-5 : ZMod p) ^ h) * (Q ^ h).coeff (p - 1) := by
    -- Notice Q5(X) = 1 - 2*(-5*X^2) + A*(-5*X^2)^2, so Q5^h has coeff (2*k) = (-5)^k * (Q^h).coeff (2*k)!
    have hscale : ∀ n : ℕ, (Q5 ^ n).coeff (2 * h) =
        Quad5.toQuad (ZMod p) ((-5 : ZMod p) ^ h) * (Q ^ n).coeff (2 * h) :=
      fun n => coeff_scaled_quartic_pow p A n h
    have hpm1 : p - 1 = 2 * h := by omega
    rw [hpm1]
    exact hscale h
  rw [hQ5_coeff, hleg, map_neg, map_one, neg_one_mul] at hcoeff
  apply h2unit.mul_left_cancel
  rw [mul_zero]
  linear_combination -hcoeff

/-! ### Part 4: Identifying the Cartier coefficient with `gModP p` via 2nd-order ODE -/

/-- The trinomial Cartier polynomial $T_h(X) = \sum_{k=0}^{\lfloor h/2 \rfloor}
\binom{h}{2k}\binom{2k}{k}(-2)^{h-2k} X^k \in \mathbb{F}_p[X]$. -/
noncomputable def trinomPoly (p : ℕ) : Polynomial (ZMod p) :=
  let h := p / 2
  ∑ k ∈ Finset.range (h / 2 + 1),
    C ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) * (-2 : ZMod p) ^ (h - 2 * k)) * X ^ k

lemma coeff_trinomPoly (p k : ℕ) :
    (trinomPoly p).coeff k =
      if k ≤ (p / 2) / 2 then
        ((p / 2).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) *
          (-2 : ZMod p) ^ (p / 2 - 2 * k)
      else 0 := by
  unfold trinomPoly
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range ((p / 2) / 2 + 1),
      (C (((p / 2).choose (2 * j) : ZMod p) * ((2 * j).choose j : ZMod p) *
        (-2 : ZMod p) ^ (p / 2 - 2 * j)) * X ^ j).coeff k =
      if j = k then
        ((p / 2).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) *
          (-2 : ZMod p) ^ (p / 2 - 2 * k)
      else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · simp [hjk, Ne.symm hjk]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range ((p / 2) / 2 + 1)) k]
  simp [Finset.mem_range]

/-- Trinomial expansion: $((1 - 2 X^2 + A X^4)^h).\text{coeff}(2h) = T_h(A)$ in `Quad5 (ZMod p)`. -/
lemma cartier_coeff_eq_eval_trinomPoly (p : ℕ) (A : Quad5 (ZMod p)) :
    let h := p / 2
    ((1 - 2 * X ^ 2 + C A * X ^ 4 : Polynomial (Quad5 (ZMod p))) ^ h).coeff (2 * h) =
      (trinomPoly p).eval₂ (Quad5.toQuad (ZMod p)) A := by
  intro h
  -- Rewrite (1 - 2*X^2 + A*X^4)^h = ((1 + C A * X^4) + (-2 * X^2))^h via add_pow!
  have hrew : (1 - 2 * X ^ 2 + C A * X ^ 4 : Polynomial (Quad5 (ZMod p))) =
      (1 + C A * X ^ 4) + (-2 * X ^ 2) := by ring
  rw [hrew, add_pow, finsetSum_coeff]
  -- Expand each term: ((1 + C A * X^4)^j * (-2 * X^2)^(h - j) * C(h, j)).coeff (2*h)
  have hterm : ∀ j ∈ Finset.range (h + 1),
      ((1 + C A * X ^ 4) ^ j * (-2 * X ^ 2) ^ (h - j) * (h.choose j : Polynomial (Quad5 (ZMod p)))).coeff (2 * h) =
        if j % 2 = 0 ∧ j / 2 ≤ h / 2 then
          Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (j.choose (j / 2) : ZMod p) *
            (-2 : ZMod p) ^ (h - j)) * A ^ (j / 2)
        else 0 := by
    intro j hj
    have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hpow2 : (-2 * X ^ 2 : Polynomial (Quad5 (ZMod p))) ^ (h - j) =
        C ((-2 : Quad5 (ZMod p)) ^ (h - j)) * X ^ (2 * (h - j)) := by
      rw [mul_pow, ← pow_mul, map_pow, map_neg, map_ofNat]
    have hbin : (1 + C A * X ^ 4 : Polynomial (Quad5 (ZMod p))) ^ j =
        ∑ r ∈ Finset.range (j + 1), C ((j.choose r : Quad5 (ZMod p)) * A ^ r) * X ^ (4 * r) := by
      rw [add_comm, add_pow]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [one_pow, mul_one, mul_pow, ← pow_mul, ← map_pow, ← map_natCast C, map_mul]
      ring
    rw [hpow2, hbin, Finset.sum_mul, Finset.sum_mul, finsetSum_coeff]
    have hinner : ∀ r ∈ Finset.range (j + 1),
        (C ((j.choose r : Quad5 (ZMod p)) * A ^ r) * X ^ (4 * r) *
          (C ((-2 : Quad5 (ZMod p)) ^ (h - j)) * X ^ (2 * (h - j))) *
          (h.choose j : Polynomial (Quad5 (ZMod p)))).coeff (2 * h) =
        if 4 * r + 2 * (h - j) = 2 * h then
          Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (j.choose r : ZMod p) *
            (-2 : ZMod p) ^ (h - j)) * A ^ r
        else 0 := by
      intro r _
      have hmul : C ((j.choose r : Quad5 (ZMod p)) * A ^ r) * X ^ (4 * r) *
          (C ((-2 : Quad5 (ZMod p)) ^ (h - j)) * X ^ (2 * (h - j))) *
          (h.choose j : Polynomial (Quad5 (ZMod p))) =
          C (Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (j.choose r : ZMod p) *
            (-2 : ZMod p) ^ (h - j)) * A ^ r) * X ^ (4 * r + 2 * (h - j)) := by
        rw [← map_natCast C (h.choose j), pow_add]
        simp only [map_mul, map_pow, map_neg, map_ofNat, map_natCast]
        ring
      rw [hmul, coeff_C_mul, coeff_X_pow]
      by_cases heq : 4 * r + 2 * (h - j) = 2 * h
      · simp [heq]
      · simp [heq, Ne.symm heq]
    rw [Finset.sum_congr rfl hinner]
    by_cases hje : j % 2 = 0 ∧ j / 2 ≤ h / 2
    · simp only [hje, and_self, ↓reduceIte]
      have hrew2 : ∀ r ∈ Finset.range (j + 1),
          (if 4 * r + 2 * (h - j) = 2 * h then
            Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (j.choose r : ZMod p) *
              (-2 : ZMod p) ^ (h - j)) * A ^ r
          else 0) =
          if r = j / 2 then
            Quad5.toQuad (ZMod p) ((h.choose j : ZMod p) * (j.choose (j / 2) : ZMod p) *
              (-2 : ZMod p) ^ (h - j)) * A ^ (j / 2)
          else 0 := by
        intro r _
        by_cases hr : r = j / 2
        · subst hr; simp [show 4 * (j / 2) + 2 * (h - j) = 2 * h by omega]
        · simp [hr, show 4 * r + 2 * (h - j) ≠ 2 * h by omega]
      rw [Finset.sum_congr rfl hrew2, Finset.sum_ite_eq' (Finset.range (j + 1)) (j / 2)]
      simp [Finset.mem_range, show j / 2 < j + 1 by omega]
    · simp only [hje, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro r _
      have hne : 4 * r + 2 * (h - j) ≠ 2 * h := by omega
      simp [hne]
  rw [Finset.sum_congr rfl hterm]
  -- Reindex even j = 2*k via Finset.sum_filter!
  rw [← Finset.sum_filter]
  unfold trinomPoly
  rw [eval₂_finsetSum]
  symm
  refine Finset.sum_nbij (fun k => 2 * k) ?_ ?_ ?_ ?_
  · intro k hk
    have hkh : k ≤ h / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega), by omega, by omega⟩
  · intro k1 _ k2 _ heq; dsimp only at heq; omega
  · intro j hj
    rcases Finset.mem_filter.mp hj with ⟨_, hje, hjd⟩
    exact ⟨j / 2, Finset.mem_range.mpr (by omega), by dsimp only; omega⟩
  · intro k hk
    have hkh : k ≤ h / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, show (2 * k) / 2 = k by omega]
    rfl

/-- `trinomPoly p` satisfies `hypOp2 (1/4) (3/4) 1 (trinomPoly p) = 0` in `Polynomial (ZMod p)`. -/
lemma hypOp2_trinomPoly (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    hypOp2 ((4 : ZMod p)⁻¹) (3 * (4 : ZMod p)⁻¹) 1 (trinomPoly p) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have h4inv : (4 : ZMod p) * (4 : ZMod p)⁻¹ = 1 := mul_inv_cancel₀ h4ne
  ext k
  rw [coeff_hypOp2, coeff_zero, coeff_trinomPoly, coeff_trinomPoly]
  by_cases hk : k + 1 ≤ h / 2
  · have hkle : k ≤ h / 2 := by omega
    have hk' : k + 1 ≤ p / 2 / 2 := hk
    have hkle' : k ≤ p / 2 / 2 := hkle
    simp only [hk', hkle', ↓reduceIte]
    -- Exact ℕ binomial recurrence:
    -- 4 * (k+1)^2 * C(h, 2k+2) * C(2k+2, k+1) = (h - 2k) * (h - 2k - 1) * C(h, 2k) * C(2k, k)
    have hnat : (k + 1) * (k + 1) * (h.choose (2 * (k + 1)) * (2 * (k + 1)).choose (k + 1)) =
        (h - 2 * k) * (h - 2 * k - 1) * (h.choose (2 * k) * (2 * k).choose k) := by
      have h1 : (2 * k + 1) * h.choose (2 * k + 1) = (h - 2 * k) * h.choose (2 * k) := by
        have := Nat.choose_succ_right_eq h (2 * k); linarith
      have h2 : (2 * k + 2) * h.choose (2 * k + 2) = (h - 2 * k - 1) * h.choose (2 * k + 1) := by
        have h2' := Nat.choose_succ_right_eq h (2 * k + 1)
        have e1 : h - (2 * k + 1) = h - 2 * k - 1 := by omega
        have e2 : 2 * k + 1 + 1 = 2 * k + 2 := by omega
        rw [e1, e2] at h2'
        linarith
      have h3 : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
        have ha : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
          have := Nat.add_one_mul_choose_eq (2 * k + 1) k
          have heq : 2 * k + 1 + 1 = 2 * (k + 1) := by omega
          rw [heq] at this; linarith
        have hb : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
          have hsym : (2 * k + 1).choose k = (2 * k + 1).choose (k + 1) := by
            have := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
            have hsub : 2 * k + 1 - k = k + 1 := by omega
            rw [hsub] at this; exact this.symm
          rw [hsym]
          have := Nat.add_one_mul_choose_eq (2 * k) k; linarith
        nlinarith
      have h2k2 : 2 * (k + 1) = 2 * k + 2 := by omega
      rw [h2k2]
      have hprod : (2 * k + 1) * (2 * k + 2) * (k + 1) * (k + 1) *
          (h.choose (2 * k + 2) * (2 * k + 2).choose (k + 1)) =
          (2 * k + 1) * (2 * k + 2) * (h - 2 * k) * (h - 2 * k - 1) *
          (h.choose (2 * k) * (2 * k).choose k) := by
        have h3' : (k + 1) * (2 * k + 2).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
          rw [← h2k2]; exact h3
        calc (2 * k + 1) * (2 * k + 2) * (k + 1) * (k + 1) *
              (h.choose (2 * k + 2) * (2 * k + 2).choose (k + 1))
            = (2 * k + 1) * ((2 * k + 2) * h.choose (2 * k + 2)) *
              (k + 1) * ((k + 1) * (2 * k + 2).choose (k + 1)) := by ring
          _ = (2 * k + 1) * ((h - 2 * k - 1) * h.choose (2 * k + 1)) *
              (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by rw [h2, h3']
          _ = (2 * k + 1) * (2 * k + 2) * ((2 * k + 1) * h.choose (2 * k + 1)) *
              (h - 2 * k - 1) * (2 * k).choose k := by ring
          _ = (2 * k + 1) * (2 * k + 2) * ((h - 2 * k) * h.choose (2 * k)) *
              (h - 2 * k - 1) * (2 * k).choose k := by rw [h1]
          _ = _ := by ring
      have hpos : 0 < (2 * k + 1) * (2 * k + 2) := by positivity
      nlinarith
    have hcast : ((k : ZMod p) + 1) ^ 2 *
        ((h.choose (2 * (k + 1)) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p)) =
        ((h - 2 * k : ℕ) : ZMod p) * ((h - 2 * k - 1 : ℕ) : ZMod p) *
          ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p)) := by
      have hc := congrArg (Nat.cast : ℕ → ZMod p) hnat
      push_cast at hc
      linear_combination hc
    have hpow : (-2 : ZMod p) ^ (h - 2 * k) = 4 * (-2 : ZMod p) ^ (h - 2 * (k + 1)) := by
      have hsub : h - 2 * k = (h - 2 * (k + 1)) + 2 := by omega
      rw [hsub, pow_add]; ring
    have hh1 : (2 : ZMod p) * ((h - 2 * k : ℕ) : ZMod p) = -(4 * (k : ZMod p) + 1) := by
      have hsum : 2 * (h - 2 * k) + (4 * k + 1) = p := by omega
      have hcz : ((2 * (h - 2 * k) + (4 * k + 1) : ℕ) : ZMod p) = 0 := by
        rw [hsum, ZMod.natCast_self]
      push_cast at hcz; linear_combination hcz
    have hh2 : (2 : ZMod p) * ((h - 2 * k - 1 : ℕ) : ZMod p) = -(4 * (k : ZMod p) + 3) := by
      have hsum : 2 * (h - 2 * k - 1) + (4 * k + 3) = p := by omega
      have hcz : ((2 * (h - 2 * k - 1) + (4 * k + 3) : ℕ) : ZMod p) = 0 := by
        rw [hsum, ZMod.natCast_self]
      push_cast at hcz; linear_combination hcz
    have hfac16 : (16 : ZMod p) * (((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p))) =
        (4 : ZMod p) * (((h - 2 * k : ℕ) : ZMod p) * ((h - 2 * k - 1 : ℕ) : ZMod p)) := by
      have h41 : (4 : ZMod p) * ((4 : ZMod p)⁻¹ + (k : ZMod p)) = 4 * (k : ZMod p) + 1 := by
        linear_combination h4inv
      have h43 : (4 : ZMod p) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)) = 4 * (k : ZMod p) + 3 := by
        linear_combination 3 * h4inv
      calc (16 : ZMod p) * (((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)))
          = ((4 : ZMod p) * ((4 : ZMod p)⁻¹ + (k : ZMod p))) *
            ((4 : ZMod p) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p))) := by ring
        _ = (4 * (k : ZMod p) + 1) * (4 * (k : ZMod p) + 3) := by rw [h41, h43]
        _ = (-(2 * ((h - 2 * k : ℕ) : ZMod p))) * (-(2 * ((h - 2 * k - 1 : ℕ) : ZMod p))) := by
            rw [hh1, hh2]; ring
        _ = _ := by ring
    have h4fac : (4 : ZMod p) * (((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p))) =
        ((h - 2 * k : ℕ) : ZMod p) * ((h - 2 * k - 1 : ℕ) : ZMod p) := by
      apply mul_left_cancel₀ h4ne
      linear_combination hfac16
    rw [hpow]
    calc ((k : ZMod p) + 1) * (1 + (k : ZMod p)) *
          ((h.choose (2 * (k + 1)) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) *
            (-2 : ZMod p) ^ (h - 2 * (k + 1))) -
        ((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)) *
          ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) *
            (4 * (-2 : ZMod p) ^ (h - 2 * (k + 1))))
        = (((k : ZMod p) + 1) ^ 2 *
            ((h.choose (2 * (k + 1)) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p)) -
          (4 * (((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)))) *
            ((h.choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p))) *
          (-2 : ZMod p) ^ (h - 2 * (k + 1)) := by ring
      _ = 0 := by rw [hcast, h4fac, sub_self, zero_mul]
  · by_cases hkle : k ≤ h / 2
    · -- Top term k = h / 2: (1/4 + k) * (3/4 + k) = 0 in ZMod p!
      have hkeq : k = h / 2 := by omega
      have hkle' : k ≤ (p / 2) / 2 := hkle
      have hk' : ¬ (k + 1 ≤ (p / 2) / 2) := hk
      simp only [hk', hkle', ↓reduceIte, mul_zero, zero_sub, neg_eq_zero]
      have hzero : ((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)) = 0 := by
        apply mul_left_cancel₀ (mul_ne_zero h4ne h4ne)
        rw [mul_zero]
        have h41 : (4 : ZMod p) * ((4 : ZMod p)⁻¹ + (k : ZMod p)) = 4 * (k : ZMod p) + 1 := by
          linear_combination h4inv
        have h43 : (4 : ZMod p) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)) = 4 * (k : ZMod p) + 3 := by
          linear_combination 3 * h4inv
        have hmod4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
        rcases hmod4 with h1 | h3
        · have h4k1 : 4 * k + 1 = p := by omega
          have hz : (4 : ZMod p) * (k : ZMod p) + 1 = 0 := by
            have := congrArg (Nat.cast : ℕ → ZMod p) h4k1
            simpa [Nat.cast_add, Nat.cast_mul] using this
          calc (4 : ZMod p) * 4 * (((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)))
              = ((4 : ZMod p) * ((4 : ZMod p)⁻¹ + (k : ZMod p))) *
                ((4 : ZMod p) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p))) := by ring
            _ = 0 := by rw [h41, hz, zero_mul]
        · have h4k3 : 4 * k + 3 = p := by omega
          have hz : (4 : ZMod p) * (k : ZMod p) + 3 = 0 := by
            have := congrArg (Nat.cast : ℕ → ZMod p) h4k3
            simpa [Nat.cast_add, Nat.cast_mul] using this
          calc (4 : ZMod p) * 4 * (((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)))
              = ((4 : ZMod p) * ((4 : ZMod p)⁻¹ + (k : ZMod p))) *
                ((4 : ZMod p) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p))) := by ring
            _ = 0 := by rw [h43, hz, mul_zero]
      rw [hzero, zero_mul]
    · have hk' : ¬ (k + 1 ≤ (p / 2) / 2) := hk
      have hkle' : ¬ (k ≤ (p / 2) / 2) := hkle
      simp [hk', hkle']

/-- `gModP p` satisfies `hypOp2 a b 1 (gModP p) = 0` in `Polynomial (ZMod p)`. -/
lemma hypOp2_gModP (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    let inv8 : ZMod p := (8 : ZMod p)⁻¹
    let ab : ZMod p × ZMod p :=
      if p % 8 = 1 ∨ p % 8 = 3 then (inv8, 3 * inv8) else (5 * inv8, 7 * inv8)
    hypOp2 ab.1 ab.2 1 (gModP p) = 0 := by
  intro inv8 ab
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have : (8 : ZMod p) = 2 * 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne
  have h8inv : (8 : ZMod p) * inv8 = 1 := mul_inv_cancel₀ h8ne
  have hcoeff : ∀ k : ℕ, (gModP p).coeff k =
      if k ≤ p / 8 then poch ab.1 k * poch ab.2 k * ((k.factorial : ZMod p) ^ 2)⁻¹ else 0 := by
    intro k
    unfold gModP
    rw [finsetSum_coeff]
    have hterm : ∀ j ∈ Finset.range (p / 8 + 1),
        (C (poch ab.1 j * poch ab.2 j * ((j.factorial : ZMod p) ^ 2)⁻¹) * X ^ j).coeff k =
        if j = k then poch ab.1 k * poch ab.2 k * ((k.factorial : ZMod p) ^ 2)⁻¹ else 0 := by
      intro j _
      rw [coeff_C_mul, coeff_X_pow]
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq' (Finset.range (p / 8 + 1)) k]
    simp [Finset.mem_range]
  ext k
  rw [coeff_hypOp2, coeff_zero, hcoeff, hcoeff]
  by_cases hk : k + 1 ≤ p / 8
  · have hkle : k ≤ p / 8 := by omega
    simp only [hk, hkle, ↓reduceIte]
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) (by omega) hdvd
    have hfac_ne : (k.factorial : ZMod p) ≠ 0 := by
      intro h0
      exact prime_not_dvd_factorial_of_lt hp (by omega) ((ZMod.natCast_eq_zero_iff _ p).mp h0)
    rw [poch_succ, poch_succ, Nat.factorial_succ, Nat.cast_mul, mul_pow, mul_inv]
    have hcancel : ((k : ZMod p) + 1) * (1 + (k : ZMod p)) * (((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹ = 1 := by
      rw [Nat.cast_add, Nat.cast_one]
      have hne2 : ((k : ZMod p) + 1) ^ 2 ≠ 0 := pow_ne_zero 2 (by simpa [Nat.cast_add, Nat.cast_one] using hk1_ne)
      calc ((k : ZMod p) + 1) * (1 + (k : ZMod p)) * (((k : ZMod p) + 1) ^ 2)⁻¹
          = ((k : ZMod p) + 1) ^ 2 * (((k : ZMod p) + 1) ^ 2)⁻¹ := by ring
        _ = 1 := mul_inv_cancel₀ hne2
    calc ((k : ZMod p) + 1) * (1 + (k : ZMod p)) *
          (poch ab.1 k * (ab.1 + (k : ZMod p)) * (poch ab.2 k * (ab.2 + (k : ZMod p))) *
            ((((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹ * ((k.factorial : ZMod p) ^ 2)⁻¹)) -
        (ab.1 + (k : ZMod p)) * (ab.2 + (k : ZMod p)) *
          (poch ab.1 k * poch ab.2 k * ((k.factorial : ZMod p) ^ 2)⁻¹)
        = (ab.1 + (k : ZMod p)) * (ab.2 + (k : ZMod p)) * poch ab.1 k * poch ab.2 k *
          ((k.factorial : ZMod p) ^ 2)⁻¹ *
          (((k : ZMod p) + 1) * (1 + (k : ZMod p)) * (((k + 1 : ℕ) : ZMod p) ^ 2)⁻¹ - 1) := by ring
      _ = 0 := by rw [hcancel, sub_self, mul_zero]
  · by_cases hkle : k ≤ p / 8
    · have hkeq : k = p / 8 := by omega
      simp only [hk, hkle, ↓reduceIte, mul_zero, zero_sub, neg_eq_zero]
      have hzero : (ab.1 + (k : ZMod p)) * (ab.2 + (k : ZMod p)) = 0 := by
        apply mul_left_cancel₀ (mul_ne_zero h8ne h8ne)
        rw [mul_zero]
        have hmod8 : p % 8 = 1 ∨ p % 8 = 3 ∨ p % 8 = 5 ∨ p % 8 = 7 := by omega
        rcases hmod8 with h1 | h3 | h5 | h7
        · have hcond : p % 8 = 1 ∨ p % 8 = 3 := Or.inl h1
          simp only [ab, hcond, ↓reduceIte]
          have hz : (8 : ZMod p) * (inv8 + (k : ZMod p)) = 0 := by
            have hnat : 1 + 8 * k = p := by omega
            have hcz : (1 : ZMod p) + 8 * (k : ZMod p) = 0 := by
              simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
            linear_combination h8inv + hcz
          calc (8 : ZMod p) * 8 * ((inv8 + (k : ZMod p)) * (3 * inv8 + (k : ZMod p)))
              = ((8 : ZMod p) * (inv8 + (k : ZMod p))) * ((8 : ZMod p) * (3 * inv8 + (k : ZMod p))) := by ring
            _ = 0 := by rw [hz, zero_mul]
        · have hcond : p % 8 = 1 ∨ p % 8 = 3 := Or.inr h3
          simp only [ab, hcond, ↓reduceIte]
          have hz : (8 : ZMod p) * (3 * inv8 + (k : ZMod p)) = 0 := by
            have hnat : 3 + 8 * k = p := by omega
            have hcz : (3 : ZMod p) + 8 * (k : ZMod p) = 0 := by
              simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
            linear_combination 3 * h8inv + hcz
          calc (8 : ZMod p) * 8 * ((inv8 + (k : ZMod p)) * (3 * inv8 + (k : ZMod p)))
              = ((8 : ZMod p) * (inv8 + (k : ZMod p))) * ((8 : ZMod p) * (3 * inv8 + (k : ZMod p))) := by ring
            _ = 0 := by rw [hz, mul_zero]
        · have hcond : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
          simp only [ab, hcond, ↓reduceIte]
          have hz : (8 : ZMod p) * (5 * inv8 + (k : ZMod p)) = 0 := by
            have hnat : 5 + 8 * k = p := by omega
            have hcz : (5 : ZMod p) + 8 * (k : ZMod p) = 0 := by
              simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
            linear_combination 5 * h8inv + hcz
          calc (8 : ZMod p) * 8 * ((5 * inv8 + (k : ZMod p)) * (7 * inv8 + (k : ZMod p)))
              = ((8 : ZMod p) * (5 * inv8 + (k : ZMod p))) * ((8 : ZMod p) * (7 * inv8 + (k : ZMod p))) := by ring
            _ = 0 := by rw [hz, zero_mul]
        · have hcond : ¬ (p % 8 = 1 ∨ p % 8 = 3) := by omega
          simp only [ab, hcond, ↓reduceIte]
          have hz : (8 : ZMod p) * (7 * inv8 + (k : ZMod p)) = 0 := by
            have hnat : 7 + 8 * k = p := by omega
            have hcz : (7 : ZMod p) + 8 * (k : ZMod p) = 0 := by
              simpa [Nat.cast_add, Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
            linear_combination 7 * h8inv + hcz
          calc (8 : ZMod p) * 8 * ((5 * inv8 + (k : ZMod p)) * (7 * inv8 + (k : ZMod p)))
              = ((8 : ZMod p) * (5 * inv8 + (k : ZMod p))) * ((8 : ZMod p) * (7 * inv8 + (k : ZMod p))) := by ring
            _ = 0 := by rw [hz, mul_zero]
      rw [hzero, zero_mul]
    · simp [hk, hkle]

/-- Chain-rule identity for $z = 4 X (1 - X)$:
$L_2(1/4, 3/4, 1; F(z)) = 4 \cdot L_2(1/8, 3/8, 1; F)(z)$. -/
private lemma hypOp2_comp_4X1subX_case13 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (F : Polynomial (ZMod p)) :
    let inv4 : ZMod p := (4 : ZMod p)⁻¹
    let inv8 : ZMod p := (8 : ZMod p)⁻¹
    let z : Polynomial (ZMod p) := 4 * X * (1 - X)
    hypOp2 inv4 (3 * inv4) 1 (F.comp z) = 4 * (hypOp2 inv8 (3 * inv8) 1 F).comp z := by
  intro inv4 inv8 z
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4]; exact mul_ne_zero h2ne h2ne
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have h8 : (8 : ZMod p) = 2 * 2 * 2 := by norm_num
    rw [h8]; exact mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne
  have h4inv : (4 : ZMod p) * inv4 = 1 := mul_inv_cancel₀ h4ne
  have h8inv : (8 : ZMod p) * inv8 = 1 := mul_inv_cancel₀ h8ne
  have hz' : derivative z = 4 * (1 - 2 * X) := by
    simp only [z, derivative_mul, derivative_ofNat, derivative_X, derivative_sub, derivative_one]
    ring
  have hz'' : derivative (derivative z) = -8 := by
    rw [hz', derivative_mul, derivative_ofNat, derivative_sub, derivative_one, derivative_mul,
      derivative_ofNat, derivative_X]
    ring
  have hd1 : derivative (F.comp z) = 4 * (1 - 2 * X) * (derivative F).comp z := by
    rw [derivative_comp, hz']
  have hd2 : derivative (derivative (F.comp z)) =
      -8 * (derivative F).comp z + 16 * (1 - 2 * X) ^ 2 * (derivative (derivative F)).comp z := by
    rw [hd1, derivative_mul, derivative_comp, hz']
    have h1 : derivative (4 * (1 - 2 * X) : Polynomial (ZMod p)) = -8 := by
      rw [← hz']; exact hz''
    rw [h1]; ring
  unfold hypOp2
  rw [hd2, hd1]
  simp only [sub_comp, add_comp, mul_comp, C_comp, X_comp, one_comp, map_one, z]
  have h2 : C (inv4 * (3 * inv4)) = 4 * C (inv8 * (3 * inv8)) := by
    rw [← map_ofNat C 4, ← map_mul]; congr 1
    have h28 : (2 : ZMod p) * inv8 = inv4 := by
      apply mul_left_cancel₀ h4ne
      linear_combination h8inv - h4inv
    rw [← h28]; ring
  have h3 : (4 : Polynomial (ZMod p)) * C (inv8 + 3 * inv8 + 1) = 6 := by
    rw [← map_ofNat C 4, ← map_mul, ← map_ofNat C 6]; congr 1
    linear_combination 2 * h8inv
  have h4 : C (inv4 + 3 * inv4 + 1) = (2 : Polynomial (ZMod p)) := by
    have : inv4 + 3 * inv4 + 1 = 2 := by linear_combination h4inv
    rw [this, map_ofNat]
  rw [h4, h2]
  have h3' : C (inv8 + 3 * inv8 + 1) * 4 = (6 : Polynomial (ZMod p)) := by
    rw [mul_comm, h3]
  linear_combination (4 * X * (1 - X) * (derivative F).comp (4 * X * (1 - X))) * h3'

/-- Chain-rule identity for $z = 4 X (1 - X)$ in Cases 5, 7 mod 8:
$L_2(1/4, 3/4, 1; (1 - 2X) G(z)) = 4 (1 - 2X) \cdot L_2(5/8, 7/8, 1; G)(z)$. -/
private lemma hypOp2_comp_4X1subX_case57 (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (G : Polynomial (ZMod p)) :
    let inv4 : ZMod p := (4 : ZMod p)⁻¹
    let inv8 : ZMod p := (8 : ZMod p)⁻¹
    let z : Polynomial (ZMod p) := 4 * X * (1 - X)
    hypOp2 inv4 (3 * inv4) 1 ((1 - 2 * X) * G.comp z) =
      4 * (1 - 2 * X) * (hypOp2 (5 * inv8) (7 * inv8) 1 G).comp z := by
  intro inv4 inv8 z
  have hp : p.Prime := Fact.out
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have h4 : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [h4]; exact mul_ne_zero h2ne h2ne
  have h8ne : (8 : ZMod p) ≠ 0 := by
    have h8 : (8 : ZMod p) = 2 * 2 * 2 := by norm_num
    rw [h8]; exact mul_ne_zero (mul_ne_zero h2ne h2ne) h2ne
  have h4inv : (4 : ZMod p) * inv4 = 1 := mul_inv_cancel₀ h4ne
  have h8inv : (8 : ZMod p) * inv8 = 1 := mul_inv_cancel₀ h8ne
  have hz' : derivative z = 4 * (1 - 2 * X) := by
    simp only [z, derivative_mul, derivative_ofNat, derivative_X, derivative_sub, derivative_one]
    ring
  have hd1 : derivative ((1 - 2 * X) * G.comp z) =
      -2 * G.comp z + 4 * (1 - 2 * X) ^ 2 * (derivative G).comp z := by
    rw [derivative_mul, derivative_sub, derivative_one, derivative_mul, derivative_ofNat,
      derivative_X, derivative_comp, hz']
    ring
  have hd2 : derivative (derivative ((1 - 2 * X) * G.comp z)) =
      -24 * (1 - 2 * X) * (derivative G).comp z +
        16 * (1 - 2 * X) ^ 3 * (derivative (derivative G)).comp z := by
    rw [hd1, derivative_add, derivative_mul, derivative_neg, derivative_ofNat, derivative_comp,
      hz', derivative_mul, derivative_mul, derivative_ofNat, derivative_pow, derivative_sub,
      derivative_one, derivative_mul, derivative_ofNat, derivative_X, derivative_comp, hz']
    simp [map_ofNat]; ring
  unfold hypOp2
  rw [hd2, hd1]
  simp only [sub_comp, add_comp, mul_comp, C_comp, X_comp, one_comp, map_one, z]
  have h4 : C (inv4 + 3 * inv4 + 1) = (2 : Polynomial (ZMod p)) := by
    have : inv4 + 3 * inv4 + 1 = 2 := by linear_combination h4inv
    rw [this, map_ofNat]
  have h3' : C (5 * inv8 + 7 * inv8 + 1) * 4 = (10 : Polynomial (ZMod p)) := by
    rw [mul_comm, ← map_ofNat C 4, ← map_mul, ← map_ofNat C 10]; congr 1
    linear_combination 6 * h8inv
  have hconst : C (inv4 * (3 * inv4)) + 2 = 4 * C (5 * inv8 * (7 * inv8)) := by
    rw [← map_ofNat C 2, ← map_add, ← map_ofNat C 4, ← map_mul]; congr 1
    have h28 : (2 : ZMod p) * inv8 = inv4 := by
      apply mul_left_cancel₀ h4ne
      linear_combination h8inv - h4inv
    have h64 : (64 : ZMod p) * inv8 ^ 2 = 1 := by
      calc (64 : ZMod p) * inv8 ^ 2 = ((8 : ZMod p) * inv8) ^ 2 := by ring
        _ = 1 := by rw [h8inv, one_pow]
    rw [← h28]
    linear_combination -2 * h64
  rw [h4]
  linear_combination
    (4 * X * (1 - X) * (1 - 2 * X) * (derivative G).comp (4 * X * (1 - X))) * h3' -
    ((1 - 2 * X) * G.comp (4 * X * (1 - X))) * hconst

/-- Uniqueness of polynomial solutions of degree $< p$ to `hypOp2 (1/4) (3/4) 1 P = 0` over `ZMod p`. -/
private lemma eq_of_hypOp2_eq_zero (p : ℕ) [Fact p.Prime] (_hp2 : p ≠ 2)
    {P Q : Polynomial (ZMod p)}
    (hPdeg : P.natDegree < p) (hQdeg : Q.natDegree < p)
    (h0 : P.coeff 0 = Q.coeff 0)
    (hP : hypOp2 ((4 : ZMod p)⁻¹) (3 * (4 : ZMod p)⁻¹) 1 P = 0)
    (hQ : hypOp2 ((4 : ZMod p)⁻¹) (3 * (4 : ZMod p)⁻¹) 1 Q = 0) : P = Q := by
  have hp : p.Prime := Fact.out
  ext k
  by_cases hkp : k < p
  · induction k with
    | zero => exact h0
    | succ k ih =>
      have hih := ih (by omega)
      have hPc := congrArg (fun R : Polynomial (ZMod p) => R.coeff k) hP
      have hQc := congrArg (fun R : Polynomial (ZMod p) => R.coeff k) hQ
      rw [coeff_hypOp2, coeff_zero] at hPc hQc
      have hk1_ne : ((k : ZMod p) + 1) ≠ 0 := by
        intro h0z
        have hcast : ((k + 1 : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_add, Nat.cast_one] using h0z
        exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hkp ((ZMod.natCast_eq_zero_iff _ p).mp hcast)
      have hsq_ne : ((k : ZMod p) + 1) * (1 + (k : ZMod p)) ≠ 0 :=
        mul_ne_zero hk1_ne (by rwa [add_comm])
      apply mul_left_cancel₀ hsq_ne
      linear_combination hPc - hQc + ((4 : ZMod p)⁻¹ + (k : ZMod p)) * (3 * (4 : ZMod p)⁻¹ + (k : ZMod p)) * hih
  · rw [coeff_eq_zero_of_natDegree_lt (by omega), coeff_eq_zero_of_natDegree_lt (by omega)]

/-- Key identity in $\mathbb{F}_p[X]$:
$T_h(X) = (-2)^h \cdot e_1(X) \cdot G_p(4 X (1 - X))$, where $e_1(X) = 1$ for
$p \equiv 1, 3 \pmod 8$ and $e_1(X) = 1 - 2 X$ for $p \equiv 5, 7 \pmod 8$. -/
lemma trinomPoly_eq_gModP_comp (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    trinomPoly p =
      C ((-2 : ZMod p) ^ (p / 2)) *
        (if p % 8 = 1 ∨ p % 8 = 3 then 1 else 1 - 2 * X) *
        (gModP p).comp (4 * X * (1 - X)) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hdegT : (trinomPoly p).natDegree < p := by
    refine lt_of_le_of_lt ?_ (show (p / 2) / 2 < p by omega)
    unfold trinomPoly
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk_le : k ≤ (p / 2) / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    refine le_trans natDegree_mul_le ?_
    refine le_trans (Nat.add_le_add (natDegree_C _).le (natDegree_X_pow_le k)) ?_
    omega
  have hdegG : (gModP p).natDegree ≤ p / 8 := by
    unfold gModP
    refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk_le : k ≤ p / 8 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    exact le_trans (natDegree_C_mul_X_pow_le _ k) hk_le
  have hdegz : (4 * X * (1 - X) : Polynomial (ZMod p)).natDegree ≤ 2 := by
    compute_degree!
  have hdegComp : ((gModP p).comp (4 * X * (1 - X))).natDegree ≤ 2 * (p / 8) := by
    rw [natDegree_comp]
    calc (gModP p).natDegree * (4 * X * (1 - X) : Polynomial (ZMod p)).natDegree
        ≤ (p / 8) * 2 := Nat.mul_le_mul hdegG hdegz
      _ = 2 * (p / 8) := mul_comm _ _
  have hdegRHS : (C ((-2 : ZMod p) ^ (p / 2)) *
      (if p % 8 = 1 ∨ p % 8 = 3 then 1 else 1 - 2 * X) *
      (gModP p).comp (4 * X * (1 - X))).natDegree < p := by
    have h1 : (C ((-2 : ZMod p) ^ (p / 2)) *
        (if p % 8 = 1 ∨ p % 8 = 3 then 1 else 1 - 2 * X)).natDegree ≤ 1 := by
      refine le_trans natDegree_mul_le ?_
      rw [natDegree_C, zero_add]
      split_ifs
      · simp
      · compute_degree!
    have h2 := natDegree_mul_le (p := C ((-2 : ZMod p) ^ (p / 2)) *
        (if p % 8 = 1 ∨ p % 8 = 3 then 1 else 1 - 2 * X))
      (q := (gModP p).comp (4 * X * (1 - X)))
    have hp2le := hp.two_le
    omega
  apply eq_of_hypOp2_eq_zero p hp2 hdegT hdegRHS
  · -- coeff 0 matches (-2)^(p/2)
    rw [coeff_trinomPoly]
    simp only [Nat.zero_le, ↓reduceIte, mul_zero, Nat.choose_zero_right, Nat.cast_one, one_mul,
      Nat.sub_zero]
    rw [coeff_zero_eq_eval_zero, eval_mul, eval_mul, eval_C, eval_comp]
    have hG0 : (gModP p).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero]
      unfold gModP
      simp only [finsetSum_coeff, coeff_C_mul, coeff_X_pow]
      rw [Finset.sum_eq_single 0]
      · simp
      · intro j _ hj
        rw [if_neg (Ne.symm hj), mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos _)) h0
    simp only [eval_mul, eval_ofNat, eval_X, eval_sub, eval_one, mul_zero, zero_mul, hG0, mul_one]
    split_ifs <;> simp
  · exact hypOp2_trinomPoly p hp2
  · -- hypOp2 on RHS = 0
    have hL2G := hypOp2_gModP p hp2
    have hscale : ∀ (c : ZMod p) (P : Polynomial (ZMod p)),
        hypOp2 ((4 : ZMod p)⁻¹) (3 * (4 : ZMod p)⁻¹) 1 (C c * P) =
          C c * hypOp2 ((4 : ZMod p)⁻¹) (3 * (4 : ZMod p)⁻¹) 1 P := by
      intro c P
      unfold hypOp2
      simp only [derivative_mul, derivative_C, zero_mul, zero_add]
      ring
    by_cases h13 : p % 8 = 1 ∨ p % 8 = 3
    · simp only [h13, ↓reduceIte, mul_one] at hL2G ⊢
      rw [hscale, hypOp2_comp_4X1subX_case13 p hp2 (gModP p), hL2G, zero_comp, mul_zero, mul_zero]
    · simp only [h13, ↓reduceIte] at hL2G ⊢
      rw [mul_assoc, hscale, hypOp2_comp_4X1subX_case57 p hp2 (gModP p), hL2G, zero_comp, mul_zero, mul_zero]

private lemma zmod5_natCast_one_ne_zero : ((1 : ℕ) : ZMod 5) ≠ 0 := by decide
private lemma zmod5_natCast_four_ne_zero : ((4 : ℕ) : ZMod 5) ≠ 0 := by decide
private lemma isSquare_zmod5_1 : IsSquare (1 : ZMod 5) := by decide
private lemma isSquare_zmod5_4 : IsSquare (4 : ZMod 5) := by decide
private lemma not_isSquare_zmod5_2 : ¬ IsSquare (2 : ZMod 5) := by decide
private lemma not_isSquare_zmod5_3 : ¬ IsSquare (3 : ZMod 5) := by decide

/-- For any prime $p \equiv 11, 13, 17, 19 \pmod{20}$, we have $(-5 : \text{ZMod } p)^{p/2} = -1$. -/
lemma neg_five_pow_half_eq_neg_one (p : ℕ) [Fact p.Prime]
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    (-5 : ZMod p) ^ (p / 2) = -1 := by
  have hp : p.Prime := Fact.out
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have hp_mod20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19 := by
    rcases h_mod with h | h | h | h <;> rw [Int.ModEq] at h <;> omega
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  have hleg : legendreSym p (-5) = -1 := by
    rw [show (-5 : ℤ) = (-1 : ℤ) * 5 by norm_num, legendreSym.mul, legendreSym.at_neg_one hp2]
    have hqr := legendreSym.quadratic_reciprocity' (p := p) (q := 5) hp2 (by decide)
    have h5mod : (5 : ℕ) / 2 = 2 := by decide
    have h1 : (-1 : ℤ) ^ (p / 2 * (5 / 2)) = 1 := by
      rw [h5mod, mul_comm, pow_mul]; norm_num
    rw [h1, one_mul] at hqr
    push_cast at hqr
    rw [← hqr]
    rcases hp_mod20 with h11 | h13 | h17 | h19
    · have hχ : ZMod.χ₄ p = -1 := by
        rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have hleg5 : legendreSym 5 p = 1 := by
        have h5 : p % 5 = 1 := by omega
        have hne : (((p % 5 : ℕ) : ℤ) : ZMod 5) ≠ 0 := by
          simp only [Int.cast_natCast]; rw [h5]; exact zmod5_natCast_one_ne_zero
        rw [legendreSym.mod 5 (p : ℤ), ← Int.natCast_emod, legendreSym.eq_one_iff 5 hne]
        simp only [Int.cast_natCast]
        rw [h5]; exact isSquare_zmod5_1
      rw [hχ, hleg5]; norm_num
    · have hχ : ZMod.χ₄ p = 1 := by
        rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have hleg5 : legendreSym 5 p = -1 := by
        have h5 : p % 5 = 3 := by omega
        rw [legendreSym.mod 5 (p : ℤ), ← Int.natCast_emod, legendreSym.eq_neg_one_iff]
        simp only [Int.cast_natCast]
        rw [h5]; exact not_isSquare_zmod5_3
      rw [hχ, hleg5]; norm_num
    · have hχ : ZMod.χ₄ p = 1 := by
        rw [ZMod.χ₄_nat_one_mod_four (by omega)]
      have hleg5 : legendreSym 5 p = -1 := by
        have h5 : p % 5 = 2 := by omega
        rw [legendreSym.mod 5 (p : ℤ), ← Int.natCast_emod, legendreSym.eq_neg_one_iff]
        simp only [Int.cast_natCast]
        rw [h5]; exact not_isSquare_zmod5_2
      rw [hχ, hleg5]; norm_num
    · have hχ : ZMod.χ₄ p = -1 := by
        rw [ZMod.χ₄_nat_three_mod_four (by omega)]
      have hleg5 : legendreSym 5 p = 1 := by
        have h5 : p % 5 = 4 := by omega
        have hne : (((p % 5 : ℕ) : ℤ) : ZMod 5) ≠ 0 := by
          simp only [Int.cast_natCast]; rw [h5]; exact zmod5_natCast_four_ne_zero
        rw [legendreSym.mod 5 (p : ℤ), ← Int.natCast_emod, legendreSym.eq_one_iff 5 hne]
        simp only [Int.cast_natCast]
        rw [h5]; exact isSquare_zmod5_4
      rw [hχ, hleg5]; norm_num
  have hpow := legendreSym.eq_pow p (-5)
  rw [hleg] at hpow
  simpa using hpow.symm

/-- **Main Inert-Prime Vanishing Theorem:**
For every prime $p \equiv 11, 13, 17, 19 \pmod{20}$, `(gModP p).eval (-4⁻¹) = 0` in `ZMod p`. -/
theorem gModP_eval_neg_inv4_eq_zero (p : ℕ) [Fact p.Prime]
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    (gModP p).eval (-(4 : ZMod p)⁻¹) = 0 := by
  have hp : p.Prime := Fact.out
  have hp_mod20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19 := by
    rcases h_mod with h | h | h | h <;> rw [Int.ModEq] at h <;> omega
  have hp2 : p ≠ 2 := by omega
  have hp5 : p ≠ 5 := by omega
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) = p - 1 := by omega
  have hleg := neg_five_pow_half_eq_neg_one p h_mod
  set inv4 : ZMod p := (4 : ZMod p)⁻¹
  set A : Quad5 (ZMod p) := ⟨2 * inv4, inv4⟩
  have hcart := cartier_coeff_eq_zero p hp2 hp5 hleg
  dsimp only at hcart
  rw [← h2h, cartier_coeff_eq_eval_trinomPoly p A, trinomPoly_eq_gModP_comp p hp2] at hcart
  rw [eval₂_mul, eval₂_mul, eval₂_C, eval₂_comp] at hcart
  -- Compute 4 * A * (1 - A) = -inv4 in Quad5 (ZMod p)!
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  have h4ne : (4 : ZMod p) ≠ 0 := by
    have : (4 : ZMod p) = 2 * 2 := by norm_num
    rw [this]; exact mul_ne_zero h2ne h2ne
  have h5ne : (5 : ZMod p) ≠ 0 := by
    intro h0
    exact hp5 ((Nat.prime_dvd_prime_iff_eq hp (by decide : Nat.Prime 5)).mp ((ZMod.natCast_eq_zero_iff 5 p).mp (by simpa using h0)))
  have h4inv : (4 : ZMod p) * inv4 = 1 := mul_inv_cancel₀ h4ne
  have h4A : (4 * X * (1 - X) : Polynomial (ZMod p)).eval₂ (Quad5.toQuad (ZMod p)) A =
      Quad5.toQuad (ZMod p) (-inv4) := by
    simp only [eval₂_mul, eval₂_ofNat, eval₂_X, eval₂_sub, eval₂_one]
    ext
    · simp only [A, Quad5.mul_re, Quad5.mul_im, Quad5.sub_re, Quad5.sub_im, Quad5.one_re,
        Quad5.one_im, Quad5.ofNat_re, Quad5.ofNat_im, Quad5.toQuad_re, zero_mul, add_zero, zero_sub]
      linear_combination (-9 * inv4) * h4inv
    · simp only [A, Quad5.mul_re, Quad5.mul_im, Quad5.sub_re, Quad5.sub_im, Quad5.one_re,
        Quad5.one_im, Quad5.ofNat_re, Quad5.ofNat_im, Quad5.toQuad_im, zero_mul, add_zero, zero_sub]
      linear_combination (-4 * inv4) * h4inv
  have heval_G : (gModP p).eval₂ (Quad5.toQuad (ZMod p)) (Quad5.toQuad (ZMod p) (-inv4)) =
      Quad5.toQuad (ZMod p) ((gModP p).eval (-inv4)) := by
    exact Polynomial.eval₂_at_apply (Quad5.toQuad (ZMod p)) (-inv4)
  rw [h4A, heval_G] at hcart
  -- Cancel units (-2)^(p/2) and (1 or 1 - 2*A)!
  have hu_pow : IsUnit (Quad5.toQuad (ZMod p) ((-2 : ZMod p) ^ (p / 2))) := by
    have hne : (-2 : ZMod p) ^ (p / 2) ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr h2ne)
    exact (IsUnit.mk0 _ hne).map (Quad5.toQuad (ZMod p))
  have hu_e : IsUnit ((if p % 8 = 1 ∨ p % 8 = 3 then (1 : Polynomial (ZMod p)) else 1 - 2 * X).eval₂
      (Quad5.toQuad (ZMod p)) A) := by
    split_ifs
    · simp
    · simp only [eval₂_sub, eval₂_one, eval₂_mul, eval₂_ofNat, eval₂_X]
      -- (1 - 2*A)^2 = 5/4, so inverse is (4/5) * (1 - 2*A)!
      refine isUnit_iff_exists_inv.mpr ⟨Quad5.toQuad (ZMod p) (4 * (5 : ZMod p)⁻¹) * (1 - 2 * A), ?_⟩
      have hsq : (1 - 2 * A) ^ 2 = Quad5.toQuad (ZMod p) (5 * inv4) := by
        ext
        · simp only [A, sq, Quad5.sub_re, Quad5.sub_im, Quad5.mul_re, Quad5.mul_im, Quad5.one_re,
            Quad5.one_im, Quad5.ofNat_re, Quad5.ofNat_im, Quad5.toQuad_re]
          linear_combination (9 * inv4 - 1) * h4inv
        · simp only [A, sq, Quad5.sub_re, Quad5.sub_im, Quad5.mul_re, Quad5.mul_im, Quad5.one_re,
            Quad5.one_im, Quad5.ofNat_re, Quad5.ofNat_im, Quad5.toQuad_im]
          linear_combination (4 * inv4) * h4inv
      calc (1 - 2 * A) * (Quad5.toQuad (ZMod p) (4 * (5 : ZMod p)⁻¹) * (1 - 2 * A))
          = Quad5.toQuad (ZMod p) (4 * (5 : ZMod p)⁻¹) * (1 - 2 * A) ^ 2 := by ring
        _ = Quad5.toQuad (ZMod p) (4 * (5 : ZMod p)⁻¹ * (5 * inv4)) := by rw [hsq, ← map_mul]
        _ = 1 := by
            have h1 : (4 : ZMod p) * (5 : ZMod p)⁻¹ * (5 * inv4) = 1 := by
              calc (4 : ZMod p) * (5 : ZMod p)⁻¹ * (5 * inv4)
                  = ((4 : ZMod p) * inv4) * ((5 : ZMod p) * (5 : ZMod p)⁻¹) := by ring
                _ = 1 := by rw [h4inv, mul_inv_cancel₀ h5ne, mul_one]
            rw [h1, map_one]
  have hG_quad : Quad5.toQuad (ZMod p) ((gModP p).eval (-inv4)) = 0 := by
    apply (hu_pow.mul hu_e).mul_left_cancel
    rw [mul_zero]
    exact hcart
  exact Quad5.toQuad_injective (by simpa [map_zero] using hG_quad)

/-- **OEIS A179524 Conjecture 3 (complete proof):**
For every prime $p \equiv 11, 13, 17, 19 \pmod{20}$,
$\sum_{k=0}^{p-1} a(k) \equiv 0 \pmod{p^2}$. -/
theorem conjecture3_main (p : ℕ) (hp : p.Prime)
    (h_mod : (p : ℤ) ≡ 11 [ZMOD 20] ∨ (p : ℤ) ≡ 13 [ZMOD 20] ∨
      (p : ℤ) ≡ 17 [ZMOD 20] ∨ (p : ℤ) ≡ 19 [ZMOD 20]) :
    ∑ k ∈ Finset.range p, a179524 k ≡ 0 [ZMOD (p : ℤ) ^ 2] := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_mod20 : p % 20 = 11 ∨ p % 20 = 13 ∨ p % 20 = 17 ∨ p % 20 = 19 := by
    rcases h_mod with h | h | h | h <;> rw [Int.ModEq] at h <;> omega
  have hp2 : p ≠ 2 := by omega
  have hzmod : (∑ k ∈ Finset.range p, (a179524 k : ZMod (p ^ 2))) = 0 :=
    sum_a179524_eq_zero_of_gModP_eval_eq_zero p hp2 (gModP_eval_neg_inv4_eq_zero p h_mod)
  rw [← Int.cast_sum] at hzmod
  have hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ ∑ k ∈ Finset.range p, a179524 k :=
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ (p ^ 2)).mp hzmod
  rw [Int.modEq_zero_iff_dvd]
  simpa [Nat.cast_pow] using hdvd

end Oeis179524Conj3
