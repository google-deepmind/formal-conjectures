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

public import Mathlib.Algebra.CharP.Frobenius
public import Mathlib.Algebra.Polynomial.Degree.Operations
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Inert-Prime Supercongruence for $\sum_{k=0}^{(p-1)/2} \binom{2k}{k}^3 \pmod{p^2}$

For every prime $p \ge 5$ with $p \equiv 3, 5, 6 \pmod 7$ (so $(-7/p) = -1$), we prove:
1. `legendreSym_neg7_of_mod7`: `legendreSym p (-7) = -1`.
2. `neg7_pow_half_eq_neg_one`: `(-7 : ZMod p) ^ ((p - 1) / 2) = -1`.
3. `p_sq_dvd_halfS0_of_inert`: `p ^ 2 ∣ halfS0 p`.

The supercongruence uses the polynomial Clausen-Legendre identity evaluated at
$Y = 3\sqrt{-7} \in (\mathbb{Z}/p^2\mathbb{Z})[\sqrt{-7}]$ (where $Y^2 - 1 = -64$),
together with the Landen quadratic transformation and reflection on the Hasse polynomial
$H_h(X) = \sum_{k=0}^h \binom{h}{k}^2 X^k \in \mathbb{F}_p[X]$.

The congruence $p^2 \mid \sum_{k=0}^{(p-1)/2} \binom{2k}{k}^3$ for these primes is a known theorem:
it was conjectured by Zhi-Wei Sun and proved by Zhi-Hong Sun
(*Congruences concerning Legendre polynomials II*, arXiv:1012.3898). The proof in this file is a
self-contained re-derivation by a different route.
-/

namespace Oeis79727Conj4

/-- The half-block central binomial cube sum $\sum_{r=0}^{(p-1)/2} \binom{2r}{r}^3$. -/
@[expose] public def halfS0 (p : ℕ) : ℕ :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1), (2 * r).choose r ^ 3

open Polynomial Finset

/-! ### Part 1: Quadratic reciprocity for $(-7/p)$ -/

private lemma not_isSquare_zmod7_3 : ¬ IsSquare (3 : ZMod 7) := by decide
private lemma not_isSquare_zmod7_5 : ¬ IsSquare (5 : ZMod 7) := by decide
private lemma not_isSquare_zmod7_6 : ¬ IsSquare (6 : ZMod 7) := by decide

public lemma legendreSym_neg7_of_mod7 {p : ℕ} [Fact p.Prime] (hp5 : 5 ≤ p)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    legendreSym p (-7) = -1 := by
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp7ne : p ≠ 7 := by omega
  have hqr := legendreSym.quadratic_reciprocity hp2 (show (7 : ℕ) ≠ 2 by decide) hp7ne
  have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    rw [legendreSym.at_neg_one hp2, ZMod.χ₄_nat_mod_four]
    have h4 : p % 4 = 1 ∨ p % 4 = 3 := by omega
    rcases h4 with h1 | h3
    · have hev : Even (p / 2) := ⟨p / 4, by omega⟩
      simp [h1, hev.neg_one_pow]
    · have hodd2 : Odd (p / 2) := ⟨p / 4, by omega⟩
      simp [h3, hodd2.neg_one_pow]
  have hpow3 : (-1 : ℤ) ^ (p / 2 * (7 / 2)) = (-1 : ℤ) ^ (p / 2) := by
    rw [show 7 / 2 = 3 by decide, mul_comm, pow_mul, show (-1 : ℤ) ^ 3 = -1 by decide]
  have h7p : legendreSym 7 (p : ℤ) = -1 := by
    rw [legendreSym.mod 7 (p : ℤ), ← Int.natCast_emod, legendreSym.eq_neg_one_iff]
    simp only [Int.cast_natCast]
    rcases hp7 with h | h | h
    · rw [h]; exact not_isSquare_zmod7_3
    · rw [h]; exact not_isSquare_zmod7_5
    · rw [h]; exact not_isSquare_zmod7_6
  rw [h7p, hpow3] at hqr
  have hp7val : legendreSym p (7 : ℤ) = -((-1 : ℤ) ^ (p / 2)) := by
    have : -1 * legendreSym p 7 = (-1 : ℤ) ^ (p / 2) := by simpa using hqr
    linarith
  have hmul : legendreSym p (-7) = legendreSym p (-1) * legendreSym p 7 := by
    rw [show (-7 : ℤ) = (-1 : ℤ) * 7 by norm_num, legendreSym.mul]
  rw [hmul, hneg1, hp7val]
  have hsq : ((-1 : ℤ) ^ (p / 2)) * ((-1 : ℤ) ^ (p / 2)) = 1 := by
    rw [← mul_pow]; norm_num
  linear_combination -hsq

/-! ### Part 2: Combinatorial identities & Clausen-Legendre polynomial identity -/

private lemma modEq_cancel_left_of_coprime {a b c m : ℤ} (hc : IsCoprime c m)
    (h : c * a ≡ c * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have h1 : m ∣ c * (b - a) := by simpa [mul_sub] using h
  exact hc.symm.dvd_of_dvd_mul_left h1

private lemma coeff_one_sub_X_pow (n r : ℕ) :
    ((1 - X : Polynomial ℤ) ^ n).coeff r = (-1 : ℤ) ^ r * (n.choose r : ℤ) := by
  have h1 : (1 - X : Polynomial ℤ) = (-X : Polynomial ℤ) + 1 := by ring
  rw [h1, add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((-X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ)).coeff r =
        if k = r then (-1 : ℤ) ^ r * (n.choose r : ℤ) else 0 := by
    intro k _
    have hmul : (-X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ) =
        C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * X ^ k := by
      rw [one_pow, mul_one, neg_pow, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases hkr : k = r
    · subst hkr; simp
    · have hne : r ≠ k := Ne.symm hkr
      simp [hkr, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hr : r ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]

private lemma coeff_one_add_X_pow (n r : ℕ) :
    ((1 + X : Polynomial ℤ) ^ n).coeff r = (n.choose r : ℤ) := by
  have h1 : (1 + X : Polynomial ℤ) = X + 1 := by ring
  rw [h1, add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ)).coeff r =
        if k = r then (n.choose r : ℤ) else 0 := by
    intro k _
    have hmul : (X : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ) =
        C (n.choose k : ℤ) * X ^ k := by
      rw [one_pow, mul_one, map_natCast]; ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases hkr : k = r
    · subst hkr; simp
    · have hne : r ≠ k := Ne.symm hkr
      simp [hkr, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hr : r ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) r]
    simp [Finset.mem_range, hr]

private lemma coeff_one_sub_X_sq_pow (n j : ℕ) :
    ((1 - X ^ 2 : Polynomial ℤ) ^ n).coeff (2 * j) = (-1 : ℤ) ^ j * (n.choose j : ℤ) := by
  have h1 : (1 - X ^ 2 : Polynomial ℤ) = (-(X ^ 2) : Polynomial ℤ) + 1 := by ring
  rw [h1, add_pow, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((-(X ^ 2) : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ)).coeff (2 * j) =
        if k = j then (-1 : ℤ) ^ j * (n.choose j : ℤ) else 0 := by
    intro k _
    have hmul : (-(X ^ 2) : Polynomial ℤ) ^ k * 1 ^ (n - k) * ((n.choose k : ℕ) : Polynomial ℤ) =
        C ((-1 : ℤ) ^ k * (n.choose k : ℤ)) * X ^ (2 * k) := by
      rw [one_pow, mul_one, neg_pow, ← pow_mul, map_mul, map_pow, map_neg, map_one, map_natCast]
      ring
    rw [hmul, coeff_C_mul, coeff_X_pow]
    by_cases hkj : k = j
    · subst hkj; simp
    · have h2 : 2 * j ≠ 2 * k := by omega
      simp [hkj, h2]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) j]
    simp [Finset.mem_range, hj]
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) j]
    simp [Finset.mem_range, hj]

private lemma sum_neg_one_pow_choose_sq (j : ℕ) :
    ∑ r ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ r * ((2 * j).choose r : ℤ) ^ 2 =
      (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) := by
  have hpoly : ((1 - X : Polynomial ℤ) ^ (2 * j)) * ((1 + X : Polynomial ℤ) ^ (2 * j)) =
      (1 - X ^ 2 : Polynomial ℤ) ^ (2 * j) := by
    rw [← mul_pow]; congr 1; ring
  have hcoeff := congrArg (fun P : Polynomial ℤ => P.coeff (2 * j)) hpoly
  rw [coeff_one_sub_X_sq_pow, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun a b => ((1 - X : Polynomial ℤ) ^ (2 * j)).coeff a *
      ((1 + X : Polynomial ℤ) ^ (2 * j)).coeff b)] at hcoeff
  rw [← hcoeff]
  refine Finset.sum_congr rfl ?_
  intro r hr
  have hrle : r ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
  rw [coeff_one_sub_X_pow, coeff_one_add_X_pow, Nat.choose_symm hrle]
  ring

private lemma vandermonde_sum_choose (m d : ℕ) :
    ∑ t ∈ Finset.range (d + 1), m.choose (d - t) * d.choose t = (m + d).choose d := by
  have h := Nat.add_choose_eq m d d
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * d.choose j)] at h
  rw [h, ← Finset.sum_range_reflect (fun t => m.choose (d - t) * d.choose t) (d + 1)]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have htd : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [show d + 1 - 1 - t = d - t by omega, show d - (d - t) = t by omega]

private noncomputable def legendrePolyU (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k * (n + k).choose k : ℕ) : ℚ) * X ^ k

private noncomputable def legendrePoly (n : ℕ) : Polynomial ℚ :=
  (legendrePolyU n).comp ((1 / 2 : ℚ) • (X - 1))

private noncomputable def intLegendre (n : ℕ) : Polynomial ℤ :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℤ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)

private lemma coeff_legendrePolyU (n k : ℕ) :
    (legendrePolyU n).coeff k = ((n.choose k * (n + k).choose k : ℕ) : ℚ) := by
  unfold legendrePolyU
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (C ((n.choose j * (n + j).choose j : ℕ) : ℚ) * X ^ j).coeff k =
        if j = k then ((n.choose k * (n + k).choose k : ℕ) : ℚ) else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k ≠ j := Ne.symm hjk; simp [hjk, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]; simp [Finset.mem_range, hkn]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero,
      Finset.sum_ite_eq' (Finset.range (n + 1)) k]; simp [Finset.mem_range, hkn]

private lemma mul_choose_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_eq_zero_of_lt (show 1 < k + 2 by omega),
        Nat.choose_eq_zero_of_lt (show 0 < k + 1 by omega)]; simp
  | succ n ih =>
    cases k with
    | zero => simp
    | succ k =>
      rw [Nat.choose_succ_succ (n + 1) (k + 1)]
      have h1 := ih (k + 1)
      have h2 := ih k
      have h3 : (n + 1).choose (k + 1) = n.choose k + n.choose (k + 1) := Nat.choose_succ_succ n k
      calc (k + 1 + 1) * ((n + 1).choose (k + 1) + (n + 1).choose (k + 1 + 1))
          = (k + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) +
              (k + 1 + 1) * (n + 1).choose (k + 1 + 1) := by ring
        _ = (n + 1) * n.choose k + (n + 1).choose (k + 1) + (n + 1) * n.choose (k + 1) := by
              rw [h1, h2]
        _ = (n + 1) * (n.choose k + n.choose (k + 1)) + (n + 1).choose (k + 1) := by ring
        _ = (n + 1) * (n + 1).choose (k + 1) + (n + 1).choose (k + 1) := by rw [← h3]
        _ = (n + 1 + 1) * (n + 1).choose (k + 1) := by ring

private lemma coeff_X_mul_eq (P : Polynomial ℚ) (k : ℕ) :
    (X * P).coeff k = if 1 ≤ k then P.coeff (k - 1) else 0 := by
  simpa using coeff_X_pow_mul' P 1 k

private lemma coeff_comp_neg_X_eq (P : Polynomial ℚ) (k : ℕ) :
    (P.comp (-X)).coeff k = (-1 : ℚ) ^ k * P.coeff k := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp [add_comp, ihP, ihQ, mul_add]
  | monomial n c =>
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp, neg_pow]
    have hneg : (-1 : Polynomial ℚ) ^ n = C ((-1 : ℚ) ^ n) := by simp
    have hmul : C c * (C ((-1 : ℚ) ^ n) * X ^ n) = C (c * (-1 : ℚ) ^ n) * X ^ n := by
      rw [map_mul]; ring
    rw [hneg, hmul, coeff_C_mul, coeff_C_mul, coeff_X_pow]
    by_cases hkn : k = n
    · subst hkn; simp [mul_comm]
    · simp [hkn]

private lemma sum_choose_sq_mul_choose_sub (n m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), n.choose k * n.choose k * (n - k).choose (m - k) =
      n.choose m * (n + m).choose m := by
  by_cases hmn : m ≤ n
  · have hstep : ∑ k ∈ Finset.range (m + 1), n.choose k * n.choose k * (n - k).choose (m - k) =
        n.choose m * ∑ k ∈ Finset.range (m + 1), n.choose (m - k) * m.choose k := by
      rw [← Finset.sum_range_reflect (fun k => n.choose (m - k) * m.choose k) (m + 1),
        Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have h1 : n.choose m * m.choose k = n.choose k * (n - k).choose (m - k) :=
        Nat.choose_mul hkm
      rw [show m + 1 - 1 - k = m - k by omega, show m - (m - k) = k by omega, Nat.choose_symm hkm]
      calc n.choose k * n.choose k * (n - k).choose (m - k)
          = n.choose k * (n.choose k * (n - k).choose (m - k)) := by ring
        _ = n.choose k * (n.choose m * m.choose k) := by rw [h1]
        _ = n.choose m * (n.choose k * m.choose k) := by ring
    rw [hstep, vandermonde_sum_choose]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul]
    apply Finset.sum_eq_zero
    intro k hk
    have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    by_cases hkn : k ≤ n
    · rw [Nat.choose_eq_zero_of_lt (show n - k < m - k by omega)]; ring
    · rw [Nat.choose_eq_zero_of_lt (show n < k by omega)]; ring

private lemma legendrePolyU_binomial_form (n : ℕ) :
    ∑ k ∈ Finset.range (n + 1), C ((n.choose k : ℚ) ^ 2) * X ^ k * (X + 1) ^ (n - k) =
      legendrePolyU n := by
  ext m
  rw [coeff_legendrePolyU, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      (C ((n.choose k : ℚ) ^ 2) * X ^ k * (X + 1) ^ (n - k)).coeff m =
        if k ≤ m then ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) else 0 := by
    intro k _
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]
      have hpow : ((X + 1 : Polynomial ℚ) ^ (n - k)).coeff (m - k) = ((n - k).choose (m - k) : ℚ) := by
        have hmap_pow : ((1 + X : Polynomial ℤ) ^ (n - k)).map (Int.castRingHom ℚ) =
            (X + 1 : Polynomial ℚ) ^ (n - k) := by
          simp only [Polynomial.map_pow, Polynomial.map_add, Polynomial.map_one, Polynomial.map_X,
            add_comm]
        rw [← hmap_pow, coeff_map, coeff_one_add_X_pow]
        simp only [Int.coe_castRingHom, Int.cast_natCast]
      rw [hpow]; push_cast; ring
    · simp [hkm]
  rw [Finset.sum_congr rfl hterm]
  by_cases hmn : m ≤ n
  · rw [show n + 1 = (m + 1) + (n - m) by omega, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range (n - m),
        (if m + 1 + x ≤ m then ((n.choose (m + 1 + x) * n.choose (m + 1 + x) *
          (n - (m + 1 + x)).choose (m - (m + 1 + x)) : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show ¬ m + 1 + x ≤ m by omega]
    rw [hz, add_zero]
    have h1 : ∑ k ∈ Finset.range (m + 1),
        (if k ≤ m then ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) else 0) =
        ∑ k ∈ Finset.range (m + 1), ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl fun k hk => by simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    rw [h1, ← Nat.cast_sum, sum_choose_sq_mul_choose_sub]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [show k ≤ m by omega, ↓reduceIte]
    rw [Nat.choose_eq_zero_of_lt (show n - k < m - k by omega)]; simp

private lemma map_intLegendre (n : ℕ) :
    (intLegendre n).map (Int.castRingHom ℚ) = (2 : ℚ) ^ n • legendrePoly n := by
  unfold intLegendre legendrePoly
  rw [← legendrePolyU_binomial_form n, Polynomial.map_sum, Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one, mul_comp, C_comp, pow_comp, X_comp, add_comp, one_comp]
  have h1 : (1 / 2 : ℚ) • (X - 1 : Polynomial ℚ) + 1 = (1 / 2 : ℚ) • (X + 1 : Polynomial ℚ) := by
    ext m; simp [coeff_smul, coeff_add, coeff_sub]; ring
  rw [h1, smul_pow, smul_pow, mul_assoc, mul_assoc, C_mul', C_mul', smul_mul_assoc,
    mul_smul_comm, smul_smul, smul_smul, smul_smul]
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_pow, Int.cast_natCast]
  have hpow2 : (2 : ℚ) ^ n = (2 : ℚ) ^ k * (2 : ℚ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_cancel' hkn]
  rw [hpow2]
  have hhalf : ∀ a : ℕ, (1 / 2 : ℚ) ^ a = ((2 : ℚ) ^ a)⁻¹ := fun a => by rw [one_div, inv_pow]
  rw [hhalf k, hhalf (n - k)]
  field_simp

private lemma intLegendre_comp_neg (n : ℕ) :
    (intLegendre n).comp (-X) = (-1 : ℤ) ^ n • intLegendre n := by
  unfold intLegendre
  rw [Polynomial.sum_comp, Finset.smul_sum]
  conv_lhs => rw [← Finset.sum_range_reflect]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  rw [show n + 1 - 1 - k = n - k by omega, show n - (n - k) = k by omega, Nat.choose_symm hkn]
  simp only [mul_comp, C_comp, pow_comp, sub_comp, add_comp, X_comp, one_comp]
  have ha : (-X - 1 : Polynomial ℤ) = (-1 : Polynomial ℤ) * (X + 1) := by ring
  have hb : (-X + 1 : Polynomial ℤ) = (-1 : Polynomial ℤ) * (X - 1) := by ring
  rw [ha, hb, mul_pow, mul_pow, ← C_mul']
  have hneg : ((-1 : Polynomial ℤ) ^ (n - k)) * ((-1 : Polynomial ℤ) ^ k) =
      C ((-1 : ℤ) ^ n) := by
    rw [← pow_add, Nat.sub_add_cancel hkn, map_pow, map_neg, map_one]
  calc C ((n.choose k : ℤ) ^ 2) * ((-1) ^ (n - k) * (X + 1) ^ (n - k)) * ((-1) ^ k * (X - 1) ^ k)
      = ((-1 : Polynomial ℤ) ^ (n - k) * (-1 : Polynomial ℤ) ^ k) *
          (C ((n.choose k : ℤ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)) := by ring
    _ = C ((-1 : ℤ) ^ n) * (C ((n.choose k : ℤ) ^ 2) * (X - 1) ^ k * (X + 1) ^ (n - k)) := by
          rw [hneg]

private lemma legendrePoly_comp_neg (n : ℕ) :
    (legendrePoly n).comp (-X) = (-1 : ℚ) ^ n • legendrePoly n := by
  have h2ne : ((2 : ℚ) ^ n) ≠ 0 := pow_ne_zero n (by norm_num)
  have hnegX : (-X : Polynomial ℚ) = (-X : Polynomial ℤ).map (Int.castRingHom ℚ) := by simp
  have h1 : (2 : ℚ) ^ n • (legendrePoly n).comp (-X) =
      (2 : ℚ) ^ n • ((-1 : ℚ) ^ n • legendrePoly n) := by
    rw [← smul_comp, ← map_intLegendre, hnegX, ← map_comp, intLegendre_comp_neg, ← C_mul',
      Polynomial.map_mul, map_C, C_mul', map_intLegendre, smul_comm]
    simp
  exact smul_right_injective (Polynomial ℚ) h2ne h1

private lemma legendrePoly_eval_one (n : ℕ) : (legendrePoly n).eval 1 = 1 := by
  unfold legendrePoly legendrePolyU
  simp only [eval_comp, eval_smul, eval_sub, eval_X, eval_one, sub_self, smul_zero,
    eval_finsetSum, eval_mul, eval_C, eval_pow]
  rw [Finset.sum_range_succ']
  have hz : ∑ k ∈ Finset.range n,
      ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) * (0 : ℚ) ^ (k + 1) = 0 := by
    apply Finset.sum_eq_zero; intro k _; rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hz, zero_add]; simp

private lemma intLegendre_eval_zero_odd (r : ℕ) :
    (intLegendre (2 * r + 1)).eval 0 = 0 := by
  have h := congrArg (fun P : Polynomial ℤ => P.eval 0) (intLegendre_comp_neg (2 * r + 1))
  simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_smul, smul_eq_mul] at h
  have hpow : (-1 : ℤ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at h; omega

private lemma intLegendre_eval_zero_even (r : ℕ) :
    (intLegendre (2 * r)).eval 0 = (-1 : ℤ) ^ r * ((2 * r).choose r : ℤ) := by
  unfold intLegendre
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    zero_sub, zero_add, one_pow, mul_one]
  rw [← sum_neg_one_pow_choose_sq r]
  refine Finset.sum_congr rfl fun k _ => by ring

private lemma legendrePolyU_ode (n : ℕ) :
    (X * (X + 1)) * derivative (derivative (legendrePolyU n)) +
      (2 * X + 1) * derivative (legendrePolyU n) =
      C ((n * (n + 1) : ℕ) : ℚ) * legendrePolyU n := by
  set P := legendrePolyU n
  ext k
  have hX2 : X * (X + 1 : Polynomial ℚ) = X ^ 2 + X := by ring
  rw [hX2, coeff_add, add_mul, add_mul, coeff_add, coeff_add, coeff_X_pow_mul', coeff_X_mul_eq,
    coeff_C_mul]
  have h2X : (2 * X : Polynomial ℚ) * derivative P = C (2 : ℚ) * (X * derivative P) := by
    rw [map_ofNat]; ring
  rw [h2X, coeff_C_mul, coeff_X_mul_eq, one_mul]
  simp only [coeff_derivative]
  have ha_step :
      (((k + 1) ^ 2 : ℕ) : ℚ) * ((n.choose (k + 1) * (n + (k + 1)).choose (k + 1) : ℕ) : ℚ) =
      ((n * (n + 1) : ℕ) : ℚ) * ((n.choose k * (n + k).choose k : ℕ) : ℚ) -
        ((k * (k + 1) : ℕ) : ℚ) * ((n.choose k * (n + k).choose k : ℕ) : ℚ) := by
    by_cases hkn : k ≤ n
    · have h1 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
        have := Nat.choose_succ_right_eq n k; linarith
      have h2 : (k + 1) * (n + k + 1).choose (k + 1) = (n + k + 1) * (n + k).choose k :=
        mul_choose_succ (n + k) k
      have hnat : (k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)) =
          (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) := by
        rw [show n + (k + 1) = n + k + 1 by omega]
        calc (k + 1) ^ 2 * (n.choose (k + 1) * (n + k + 1).choose (k + 1))
            = ((k + 1) * n.choose (k + 1)) * ((k + 1) * (n + k + 1).choose (k + 1)) := by ring
          _ = ((n - k) * n.choose k) * ((n + k + 1) * (n + k).choose k) := by rw [h1, h2]
          _ = (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) := by ring
      have hq : (((k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)) : ℕ) : ℚ) =
          (((n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hkn] at hq ⊢; linarith
    · rw [Nat.choose_eq_zero_of_lt (show n < k + 1 by omega),
        Nat.choose_eq_zero_of_lt (show n < k by omega)]; simp
  dsimp only [P]
  cases k with
  | zero =>
    simp only [Nat.not_le_of_lt (show 0 < 2 by omega), Nat.not_le_of_lt (show 0 < 1 by omega),
      ↓reduceIte, zero_add, Nat.cast_zero, mul_zero, zero_mul, add_zero, coeff_legendrePolyU] at ha_step ⊢
    push_cast at ha_step ⊢; linarith
  | succ k =>
    cases k with
    | zero =>
      simp only [show ¬ 2 ≤ 1 by omega, show 1 ≤ 1 by omega, ↓reduceIte, Nat.sub_self,
        zero_add, coeff_legendrePolyU] at ha_step ⊢
      push_cast at ha_step ⊢; linarith
    | succ k =>
      simp only [show 2 ≤ k + 2 by omega, show 1 ≤ k + 2 by omega, ↓reduceIte,
        show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega, coeff_legendrePolyU] at ha_step ⊢
      push_cast at ha_step ⊢; linarith

private lemma legendrePoly_ode (n : ℕ) :
    (X ^ 2 - 1) * derivative (derivative (legendrePoly n)) +
      2 * X * derivative (legendrePoly n) =
      C ((n * (n + 1) : ℕ) : ℚ) * legendrePoly n := by
  set u : Polynomial ℚ := (1 / 2 : ℚ) • (X - 1)
  have hu_eq : u = C (1 / 2 : ℚ) * (X - 1) := by rw [C_mul']
  have hdu : derivative u = C (1 / 2 : ℚ) := by
    rw [hu_eq, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub, derivative_X,
      derivative_one, sub_zero, mul_one]
  have hd1 : derivative (legendrePoly n) =
      C (1 / 2 : ℚ) * (derivative (legendrePolyU n)).comp u := by
    unfold legendrePoly; rw [derivative_comp, hdu]
  have hd2 : derivative (derivative (legendrePoly n)) =
      C (1 / 4 : ℚ) * (derivative (derivative (legendrePolyU n))).comp u := by
    rw [hd1, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, hdu,
      ← mul_assoc, ← map_mul]; norm_num
  have hode := congrArg (fun R : Polynomial ℚ => R.comp u) (legendrePolyU_ode n)
  simp only [add_comp, mul_comp, C_comp, X_comp, one_comp, ofNat_comp, Nat.cast_ofNat] at hode
  have h2half : (2 : Polynomial ℚ) * C (1 / 2 : ℚ) = 1 := by
    rw [← map_ofNat C 2, ← map_mul]; norm_num
  have hu1 : u * (u + 1) = C (1 / 4 : ℚ) * (X ^ 2 - 1) := by
    rw [hu_eq]
    have h4 : C (1 / 4 : ℚ) = C (1 / 2 : ℚ) * C (1 / 2 : ℚ) := by rw [← map_mul]; norm_num
    have h1 : (1 : Polynomial ℚ) = C (1 / 2 : ℚ) * 2 := by rw [mul_comm, h2half]
    rw [h4]
    calc C (1 / 2 : ℚ) * (X - 1) * (C (1 / 2 : ℚ) * (X - 1) + 1)
        = C (1 / 2 : ℚ) * (X - 1) * (C (1 / 2 : ℚ) * (X - 1) + C (1 / 2 : ℚ) * 2) := by rw [← h1]
      _ = C (1 / 2 : ℚ) * C (1 / 2 : ℚ) * (X ^ 2 - 1) := by ring
  have hu2 : 2 * u + 1 = X := by
    rw [hu_eq]
    calc 2 * (C (1 / 2 : ℚ) * (X - 1)) + 1 = (2 * C (1 / 2 : ℚ)) * (X - 1) + 1 := by ring
      _ = 1 * (X - 1) + 1 := by rw [h2half]
      _ = X := by ring
  rw [hu1, hu2] at hode
  rw [hd2, hd1]
  have hhalf : (2 : Polynomial ℚ) * X * (C (1 / 2 : ℚ) * (derivative (legendrePolyU n)).comp u) =
      X * (derivative (legendrePolyU n)).comp u := by
    calc 2 * X * (C (1 / 2 : ℚ) * (derivative (legendrePolyU n)).comp u)
        = (2 * C (1 / 2 : ℚ)) * (X * (derivative (legendrePolyU n)).comp u) := by ring
      _ = X * (derivative (legendrePolyU n)).comp u := by rw [h2half, one_mul]
  rw [hhalf]
  calc (X ^ 2 - 1) * (C (1 / 4 : ℚ) * (derivative (derivative (legendrePolyU n))).comp u) +
        X * (derivative (legendrePolyU n)).comp u
      = C (1 / 4 : ℚ) * (X ^ 2 - 1) * (derivative (derivative (legendrePolyU n))).comp u +
        X * (derivative (legendrePolyU n)).comp u := by ring
    _ = C ((n * (n + 1) : ℕ) : ℚ) * legendrePoly n := hode

private lemma sq_ode_of_legendre_ode (P : Polynomial ℚ) (lam : ℚ)
    (hode : (X ^ 2 - 1) * derivative (derivative P) + 2 * X * derivative P = C lam * P) :
    let W := P ^ 2
    (X ^ 2 - 1) ^ 2 * derivative (derivative (derivative W)) +
      6 * X * (X ^ 2 - 1) * derivative (derivative W) +
      (2 * (X ^ 2 - 1) + 4 * X ^ 2 - 4 * C lam * (X ^ 2 - 1)) * derivative W -
      4 * C lam * X * W = 0 := by
  intro W
  have hP2 : (X ^ 2 - 1) * derivative (derivative P) = C lam * P - 2 * X * derivative P := by
    linear_combination hode
  have hC2 : C (2 : ℚ) = (2 : Polynomial ℚ) := map_ofNat C 2
  have hW1 : derivative W = 2 * P * derivative P := by
    simp only [W, derivative_pow, Nat.cast_ofNat, hC2]; ring
  have hW2 : derivative (derivative W) = 2 * (derivative P) ^ 2 + 2 * P * derivative (derivative P) := by
    rw [hW1, derivative_mul, derivative_mul, derivative_ofNat]; ring
  have hkey : 2 * (X ^ 2 - 1) * (derivative P) ^ 2 =
      (X ^ 2 - 1) * derivative (derivative W) + 2 * X * derivative W - 2 * C lam * W := by
    rw [hW2, hW1]
    have hWdef : W = P ^ 2 := rfl
    rw [hWdef]
    linear_combination -2 * P * hP2
  have hdiff := congrArg derivative hkey
  have hdL : derivative (2 * (X ^ 2 - 1) * (derivative P) ^ 2) =
      4 * X * (derivative P) ^ 2 + 4 * (X ^ 2 - 1) * derivative P * derivative (derivative P) := by
    rw [derivative_mul, derivative_mul, derivative_ofNat, derivative_sub, derivative_pow,
      derivative_X, derivative_one, derivative_pow]
    simp only [Nat.cast_ofNat, hC2]; ring
  have hdR : derivative ((X ^ 2 - 1) * derivative (derivative W) + 2 * X * derivative W -
      2 * C lam * W) =
      (X ^ 2 - 1) * derivative (derivative (derivative W)) +
        4 * X * derivative (derivative W) + (2 - 2 * C lam) * derivative W := by
    rw [derivative_sub, derivative_add, derivative_mul, derivative_mul, derivative_mul,
      derivative_sub, derivative_pow, derivative_X, derivative_one, derivative_mul,
      derivative_ofNat, derivative_mul, derivative_ofNat, derivative_C]
    simp only [Nat.cast_ofNat, hC2]; ring
  rw [hdL, hdR] at hdiff
  have hL_simp : 4 * X * (derivative P) ^ 2 + 4 * (X ^ 2 - 1) * derivative P * derivative (derivative P) =
      -4 * X * (derivative P) ^ 2 + 2 * C lam * derivative W := by
    rw [hW1]; linear_combination 4 * derivative P * hP2
  rw [hL_simp] at hdiff
  linear_combination (X ^ 2 - 1) * hdiff.symm - 2 * X * hkey

private noncomputable def clausenOp (n : ℕ) (F : Polynomial ℚ) : Polynomial ℚ :=
  let lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
  X ^ 2 * (4 * X + 1) * derivative (derivative (derivative F)) +
    (18 * X ^ 2 + 3 * X) * derivative (derivative F) +
    ((12 - 4 * C lam) * X + 1) * derivative F -
    2 * C lam * F

private lemma clausenOp_sub (n : ℕ) (F G : Polynomial ℚ) :
    clausenOp n (F - G) = clausenOp n F - clausenOp n G := by
  unfold clausenOp; simp only [derivative_sub]; ring

private lemma clausenOp_eq_zero_of_comp_ode (n : ℕ) (F : Polynomial ℚ)
    (hode :
      let z : Polynomial ℚ := C (1 / 4 : ℚ) * (X ^ 2 - 1)
      let W := F.comp z
      let lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
      (X ^ 2 - 1) ^ 2 * derivative (derivative (derivative W)) +
        6 * X * (X ^ 2 - 1) * derivative (derivative W) +
        (2 * (X ^ 2 - 1) + 4 * X ^ 2 - 4 * C lam * (X ^ 2 - 1)) * derivative W -
        4 * C lam * X * W = 0) :
    clausenOp n F = 0 := by
  set z : Polynomial ℚ := C (1 / 4 : ℚ) * (X ^ 2 - 1)
  set lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
  have hC2 : C (2 : ℚ) = (2 : Polynomial ℚ) := map_ofNat C 2
  have hdz : derivative z = C (1 / 2 : ℚ) * X := by
    simp only [z, derivative_mul, derivative_C, zero_mul, zero_add, derivative_sub,
      derivative_pow, derivative_X, derivative_one, Nat.cast_ofNat, hC2]
    have h : C (1 / 4 : ℚ) * (2 : Polynomial ℚ) = C (1 / 2 : ℚ) := by
      rw [← hC2, ← map_mul]; norm_num
    calc C (1 / 4 : ℚ) * (2 * X ^ (2 - 1) * 1 - 0) = (C (1 / 4 : ℚ) * 2) * X := by ring
      _ = C (1 / 2 : ℚ) * X := by rw [h]
  have hd1 : derivative (F.comp z) = C (1 / 2 : ℚ) * X * (derivative F).comp z := by
    rw [derivative_comp, hdz]
  have hd2 : derivative (derivative (F.comp z)) =
      C (1 / 2 : ℚ) * (derivative F).comp z +
        C (1 / 4 : ℚ) * X ^ 2 * (derivative (derivative F)).comp z := by
    rw [hd1, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add, derivative_X,
      mul_one, derivative_comp, hdz]
    have h4 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    calc C (1 / 2 : ℚ) * (derivative F).comp z +
          C (1 / 2 : ℚ) * X * (C (1 / 2 : ℚ) * X * (derivative (derivative F)).comp z)
        = C (1 / 2 : ℚ) * (derivative F).comp z +
          (C (1 / 2 : ℚ) * C (1 / 2 : ℚ)) * X ^ 2 * (derivative (derivative F)).comp z := by ring
      _ = C (1 / 2 : ℚ) * (derivative F).comp z +
          C (1 / 4 : ℚ) * X ^ 2 * (derivative (derivative F)).comp z := by rw [h4]
  have hd3 : derivative (derivative (derivative (F.comp z))) =
      C (3 / 4 : ℚ) * X * (derivative (derivative F)).comp z +
        C (1 / 8 : ℚ) * X ^ 3 * (derivative (derivative (derivative F))).comp z := by
    rw [hd2, derivative_add, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_comp, hdz, derivative_mul, derivative_mul, derivative_C, zero_mul, zero_add,
      derivative_pow, derivative_X, derivative_comp, hdz]
    have h4 : C (1 / 2 : ℚ) * C (1 / 2 : ℚ) = C (1 / 4 : ℚ) := by rw [← map_mul]; norm_num
    have h8 : C (1 / 4 : ℚ) * C (1 / 2 : ℚ) = C (1 / 8 : ℚ) := by rw [← map_mul]; norm_num
    have h34 : C (1 / 4 : ℚ) + C (1 / 4 : ℚ) * 2 = C (3 / 4 : ℚ) := by
      rw [← hC2, ← map_mul, ← map_add]; norm_num
    simp only [Nat.cast_ofNat, hC2]
    calc C (1 / 2 : ℚ) * (C (1 / 2 : ℚ) * X * (derivative (derivative F)).comp z) +
          (C (1 / 4 : ℚ) * (2 * X ^ (2 - 1) * 1) * (derivative (derivative F)).comp z +
            C (1 / 4 : ℚ) * X ^ 2 * (C (1 / 2 : ℚ) * X * (derivative (derivative (derivative F))).comp z))
        = (C (1 / 2 : ℚ) * C (1 / 2 : ℚ) + C (1 / 4 : ℚ) * 2) * X * (derivative (derivative F)).comp z +
          (C (1 / 4 : ℚ) * C (1 / 2 : ℚ)) * X ^ 3 * (derivative (derivative (derivative F))).comp z := by ring
      _ = C (3 / 4 : ℚ) * X * (derivative (derivative F)).comp z +
          C (1 / 8 : ℚ) * X ^ 3 * (derivative (derivative (derivative F))).comp z := by rw [h4, h34, h8]
  have hz_sub : X ^ 2 - 1 = 4 * z := by
    have h4 : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    calc X ^ 2 - 1 = 1 * (X ^ 2 - 1) := by ring
      _ = (4 * C (1 / 4 : ℚ)) * (X ^ 2 - 1) := by rw [h4]
      _ = 4 * z := by simp only [z]; ring
  have hX2 : X ^ 2 = 4 * z + 1 := by linear_combination hz_sub
  have hcomp_zero : 2 * X * (clausenOp n F).comp z = 0 := by
    have hL : (clausenOp n F).comp z =
        z ^ 2 * (4 * z + 1) * (derivative (derivative (derivative F))).comp z +
          (18 * z ^ 2 + 3 * z) * (derivative (derivative F)).comp z +
          ((12 - 4 * C lam) * z + 1) * (derivative F).comp z -
          2 * C lam * F.comp z := by
      unfold clausenOp; dsimp only
      simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, one_comp, ofNat_comp,
        Nat.cast_ofNat]; rfl
    rw [hL]
    have hode' :
        (4 * z) ^ 2 * (C (3 / 4 : ℚ) * X * (derivative (derivative F)).comp z +
          C (1 / 8 : ℚ) * X ^ 3 * (derivative (derivative (derivative F))).comp z) +
        6 * X * (4 * z) * (C (1 / 2 : ℚ) * (derivative F).comp z +
          C (1 / 4 : ℚ) * X ^ 2 * (derivative (derivative F)).comp z) +
        (2 * (4 * z) + 4 * X ^ 2 - 4 * C lam * (4 * z)) * (C (1 / 2 : ℚ) * X * (derivative F).comp z) -
        4 * C lam * X * F.comp z = 0 := by
      have := hode; dsimp only at this; rw [hd3, hd2, hd1, hz_sub] at this; exact this
    have hc34 : (16 : Polynomial ℚ) * C (3 / 4 : ℚ) = 12 := by
      rw [← map_ofNat C 16, ← map_ofNat C 12, ← map_mul]; norm_num
    have hc18 : (16 : Polynomial ℚ) * C (1 / 8 : ℚ) = 2 := by
      rw [← map_ofNat C 16, ← hC2, ← map_mul]; norm_num
    have hc12 : (2 : Polynomial ℚ) * C (1 / 2 : ℚ) = 1 := by
      rw [← hC2, ← map_mul]; norm_num
    have hc14 : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    have hX3 : X ^ 3 = X * (4 * z + 1) := by linear_combination X * hX2
    rw [hX3, hX2] at hode'
    linear_combination hode'
      - z ^ 2 * X * (derivative (derivative F)).comp z * hc34
      - z ^ 2 * X * (4 * z + 1) * (derivative (derivative (derivative F))).comp z * hc18
      - 6 * z * X * (4 * z + 1) * (derivative (derivative F)).comp z * hc14
      - (12 * z + (4 * z + 2 * (4 * z + 1) - 8 * C lam * z)) * X * (derivative F).comp z * hc12
  have h2Xne : (2 * X : Polynomial ℚ) ≠ 0 := by
    intro h0; have := congrArg (fun R : Polynomial ℚ => R.coeff 1) h0; simp at this
  have hcz : (clausenOp n F).comp z = 0 := (mul_eq_zero.mp hcomp_zero).resolve_left h2Xne
  by_contra hne
  have hinf : Set.Infinite (Set.range (fun k : ℕ => ((k : ℚ) ^ 2 - 1) / 4)) := by
    refine Set.infinite_range_of_injective ?_
    intro a b hab
    have hnat : a * a = b * b := by
      have : ((a * a : ℕ) : ℚ) = ((b * b : ℕ) : ℚ) := by push_cast; linarith
      exact Nat.cast_injective this
    nlinarith
  have hsub : Set.range (fun k : ℕ => ((k : ℚ) ^ 2 - 1) / 4) ⊆ ((clausenOp n F).roots.toFinset : Set ℚ) := by
    rintro _ ⟨k, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hne, IsRoot.def]
    have he := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) hcz
    simp only [eval_comp, eval_zero, z, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one] at he
    convert he using 2; ring
  exact hinf (((clausenOp n F).roots.toFinset.finite_toSet).subset hsub)

private lemma coeff_clausenOp (n : ℕ) (F : Polynomial ℚ) (k : ℕ) :
    (clausenOp n F).coeff k =
      (((k + 1) ^ 3 : ℕ) : ℚ) * F.coeff (k + 1) +
        (2 * (2 * (k : ℚ) + 1) * ((k : ℚ) * ((k : ℚ) + 1) - (n : ℚ) * ((n : ℚ) + 1))) * F.coeff k := by
  unfold clausenOp; dsimp only
  set lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
  have h1 : X ^ 2 * (4 * X + 1) * derivative (derivative (derivative F)) =
      C (4 : ℚ) * (X ^ 3 * derivative (derivative (derivative F))) +
        X ^ 2 * derivative (derivative (derivative F)) := by
    rw [map_ofNat]; ring
  have h2 : (18 * X ^ 2 + 3 * X) * derivative (derivative F) =
      C (18 : ℚ) * (X ^ 2 * derivative (derivative F)) +
        C (3 : ℚ) * (X * derivative (derivative F)) := by
    simp only [map_ofNat]; ring
  have h3 : ((12 - 4 * C lam) * X + 1) * derivative F =
      C (12 - 4 * lam) * (X * derivative F) + derivative F := by
    simp only [map_sub, map_mul, map_ofNat]; ring
  have h4 : 2 * C lam * F = C (2 * lam) * F := by simp only [map_mul, map_ofNat]
  rw [h1, h2, h3, h4]
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_pow_mul', coeff_X_mul_eq]
  cases k with
  | zero =>
    simp only [show ¬ 3 ≤ 0 by omega, show ¬ 2 ≤ 0 by omega, show ¬ 1 ≤ 0 by omega,
      ↓reduceIte, coeff_derivative, Nat.cast_zero, zero_add]
    simp only [lam]; push_cast; ring
  | succ k =>
    cases k with
    | zero =>
      simp only [show ¬ 3 ≤ 1 by omega, show ¬ 2 ≤ 1 by omega, show 1 ≤ 1 by omega,
        ↓reduceIte, Nat.sub_self, coeff_derivative]
      simp only [lam]; push_cast; ring
    | succ k =>
      cases k with
      | zero =>
        simp only [show ¬ 3 ≤ 2 by omega, show 2 ≤ 2 by omega, show 1 ≤ 2 by omega,
          ↓reduceIte, Nat.sub_self, show 2 - 1 = 1 by omega, coeff_derivative]
        simp only [lam]; push_cast; ring
      | succ k =>
        simp only [show 3 ≤ k + 3 by omega, show 2 ≤ k + 3 by omega, show 1 ≤ k + 3 by omega,
          ↓reduceIte, show k + 3 - 3 = k by omega, show k + 3 - 2 = k + 1 by omega,
          show k + 3 - 1 = k + 2 by omega, coeff_derivative]
        simp only [lam]; push_cast; ring

private noncomputable def clausenPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) * X ^ k

private lemma coeff_clausenPoly (n k : ℕ) :
    (clausenPoly n).coeff k = ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) := by
  unfold clausenPoly; rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (C ((n.choose j * (n + j).choose j * (2 * j).choose j : ℕ) : ℚ) * X ^ j).coeff k =
        if j = k then ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) else 0 := by
    intro j _; rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k ≠ j := Ne.symm hjk; simp [hjk, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]; simp [Finset.mem_range, hkn]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul, Nat.cast_zero,
      Finset.sum_ite_eq' (Finset.range (n + 1)) k]; simp [Finset.mem_range, hkn]

private lemma central_choose_succ_mul (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h3 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
    have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    rw [show 2 * k + 1 - k = k + 1 by omega] at hs
    rw [← hs]; have h4 := mul_choose_succ (2 * k) k; linarith
  have h4 : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
    rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega]
    have h5 := mul_choose_succ (2 * k + 1) k; linarith
  have hmul : (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1)) =
      (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by
    calc (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1))
        = (k + 1) * ((2 * (k + 1)).choose (k + 1) * (k + 1)) := by ring
      _ = (k + 1) * ((2 * k + 2) * (2 * k + 1).choose k) := by rw [h4]
      _ = 2 * (k + 1) * ((2 * k + 1).choose k * (k + 1)) := by ring
      _ = 2 * (k + 1) * ((2 * k + 1) * (2 * k).choose k) := by rw [h3]
      _ = (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k) := by ring
  exact Nat.eq_of_mul_eq_mul_left (Nat.succ_pos k) hmul

private lemma clausenOp_clausenPoly (n : ℕ) : clausenOp n (clausenPoly n) = 0 := by
  ext k
  rw [coeff_clausenOp, coeff_clausenPoly, coeff_clausenPoly, coeff_zero]
  by_cases hkn : k ≤ n
  · have h1 : (k + 1) * n.choose (k + 1) = (n - k) * n.choose k := by
      have := Nat.choose_succ_right_eq n k; linarith
    have h2 : (k + 1) * (n + k + 1).choose (k + 1) = (n + k + 1) * (n + k).choose k :=
      mul_choose_succ (n + k) k
    have h3 := central_choose_succ_mul k
    have hnat : (k + 1) ^ 3 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1) * (2 * (k + 1)).choose (k + 1)) =
        2 * (2 * k + 1) * (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k * (2 * k).choose k) := by
      rw [show n + (k + 1) = n + k + 1 by omega]
      calc (k + 1) ^ 3 * (n.choose (k + 1) * (n + k + 1).choose (k + 1) * (2 * (k + 1)).choose (k + 1))
          = ((k + 1) * n.choose (k + 1)) * ((k + 1) * (n + k + 1).choose (k + 1)) *
              ((k + 1) * (2 * (k + 1)).choose (k + 1)) := by ring
        _ = ((n - k) * n.choose k) * ((n + k + 1) * (n + k).choose k) *
              (2 * (2 * k + 1) * (2 * k).choose k) := by rw [h1, h2, h3]
        _ = 2 * (2 * k + 1) * (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k * (2 * k).choose k) := by ring
    have hq : (((k + 1) ^ 3 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1) *
        (2 * (k + 1)).choose (k + 1)) : ℕ) : ℚ) =
        ((2 * (2 * k + 1) * (n - k) * (n + k + 1) *
          (n.choose k * (n + k).choose k * (2 * k).choose k) : ℕ) : ℚ) := by
      exact_mod_cast hnat
    push_cast [Nat.cast_sub hkn] at hq ⊢; linarith
  · rw [Nat.choose_eq_zero_of_lt (show n < k + 1 by omega),
      Nat.choose_eq_zero_of_lt (show n < k by omega)]; simp

private lemma exists_comp_z_of_even (W : Polynomial ℚ) (heven : W.comp (-X) = W) :
    ∃ F : Polynomial ℚ, F.comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) = W := by
  set G : Polynomial ℚ :=
    ∑ k ∈ Finset.range (W.natDegree / 2 + 1), C (W.coeff (2 * k)) * X ^ k
  have hG : G.comp (X ^ 2) = W := by
    ext m
    rw [Polynomial.sum_comp, finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.range (W.natDegree / 2 + 1),
        ((C (W.coeff (2 * k)) * X ^ k).comp (X ^ 2)).coeff m =
          if 2 * k = m then W.coeff m else 0 := by
      intro k _
      simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
      by_cases hkm : 2 * k = m
      · subst hkm; simp
      · have hne : m ≠ 2 * k := Ne.symm hkm; simp [hkm, hne]
    rw [Finset.sum_congr rfl hterm]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : m = 2 * r := by omega
      subst hm
      by_cases hrle : r ≤ W.natDegree / 2
      · have hsum : ∑ k ∈ Finset.range (W.natDegree / 2 + 1),
            (if 2 * k = 2 * r then W.coeff (2 * r) else 0) =
            ∑ k ∈ Finset.range (W.natDegree / 2 + 1),
            (if k = r then W.coeff (2 * r) else 0) :=
          Finset.sum_congr rfl fun k _ => by simp [show 2 * k = 2 * r ↔ k = r by omega]
        rw [hsum, Finset.sum_ite_eq' (Finset.range (W.natDegree / 2 + 1)) r]
        simp [Finset.mem_range, hrle]
      · rw [coeff_eq_zero_of_natDegree_lt (show W.natDegree < 2 * r by omega)]
        apply Finset.sum_eq_zero; intro k hk
        have hkle : k ≤ W.natDegree / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [show 2 * k ≠ 2 * r by omega]
    · subst hr
      have hodd0 : W.coeff (2 * r + 1) = 0 := by
        have h := congrArg (fun R : Polynomial ℚ => R.coeff (2 * r + 1)) heven
        rw [coeff_comp_neg_X_eq] at h
        have hpow : (-1 : ℚ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow] at h; linarith
      rw [hodd0]
      apply Finset.sum_eq_zero; intro k _; simp [show 2 * k ≠ 2 * r + 1 by omega]
  refine ⟨G.comp (4 * X + 1), ?_⟩
  rw [comp_assoc]
  have hcancel : (4 * X + 1 : Polynomial ℚ).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) = X ^ 2 := by
    simp only [add_comp, mul_comp, ofNat_comp, Nat.cast_ofNat, X_comp, one_comp]
    have h4 : (4 : Polynomial ℚ) * C (1 / 4 : ℚ) = 1 := by
      rw [← map_ofNat C 4, ← map_mul]; norm_num
    calc 4 * (C (1 / 4 : ℚ) * (X ^ 2 - 1)) + 1 = (4 * C (1 / 4 : ℚ)) * (X ^ 2 - 1) + 1 := by ring
      _ = 1 * (X ^ 2 - 1) + 1 := by rw [h4]
      _ = X ^ 2 := by ring
  rw [hcancel, hG]

private theorem clausen_legendre_rat (n : ℕ) :
    (legendrePoly n) ^ 2 = (clausenPoly n).comp (C (1 / 4 : ℚ) * (X ^ 2 - 1)) := by
  have heven : ((legendrePoly n) ^ 2).comp (-X) = (legendrePoly n) ^ 2 := by
    rw [pow_comp, legendrePoly_comp_neg, smul_pow]
    have h1 : ((-1 : ℚ) ^ n) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
    rw [h1, one_smul]
  obtain ⟨F, hF⟩ := exists_comp_z_of_even ((legendrePoly n) ^ 2) heven
  suffices hEQ : F = clausenPoly n by rw [← hF, hEQ]
  set E := F - clausenPoly n
  suffices hE0 : E = 0 by exact sub_eq_zero.mp hE0
  have hF_op : clausenOp n F = 0 := by
    apply clausenOp_eq_zero_of_comp_ode n F
    dsimp only; rw [hF]
    exact sq_ode_of_legendre_ode (legendrePoly n) ((n * (n + 1) : ℕ) : ℚ) (legendrePoly_ode n)
  have hE_op : clausenOp n E = 0 := by
    rw [clausenOp_sub, hF_op, clausenOp_clausenPoly, sub_self]
  have hE0_coeff : E.coeff 0 = 0 := by
    have heF : F.eval 0 = 1 := by
      have h := congrArg (fun R : Polynomial ℚ => R.eval 1) hF
      simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one,
        one_pow, sub_self, mul_zero, legendrePoly_eval_one] at h; exact h
    have heQ : (clausenPoly n).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_clausenPoly]; simp
    rw [coeff_zero_eq_eval_zero, eval_sub, heF, heQ, sub_self]
  ext k
  rw [coeff_zero]
  induction k with
  | zero => exact hE0_coeff
  | succ k ih =>
    have hc := congrArg (fun R : Polynomial ℚ => R.coeff k) hE_op
    rw [coeff_clausenOp, coeff_zero, ih, mul_zero, add_zero] at hc
    exact (mul_eq_zero.mp hc).resolve_left (by positivity)

private theorem clausen_legendre_int (n : ℕ) :
    (intLegendre n) ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        C (((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℤ) * (4 : ℤ) ^ (n - k)) *
          (X ^ 2 - 1) ^ k := by
  apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  rw [Polynomial.map_pow, map_intLegendre, smul_pow, clausen_legendre_rat, Polynomial.map_sum]
  unfold clausenPoly
  rw [Polynomial.sum_comp, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro k hk
  have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
  simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
    Polynomial.map_one, mul_comp, C_comp, pow_comp, X_comp]
  rw [mul_pow, ← C_pow, ← mul_assoc, ← map_mul, C_mul', C_mul', smul_smul]
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
  have h4n : ((2 : ℚ) ^ n) ^ 2 = (4 : ℚ) ^ n := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4split : (4 : ℚ) ^ n = (4 : ℚ) ^ (n - k) * (4 : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [h4n, h4split, one_div, inv_pow]; field_simp

private lemma central_choose_sq_modEq_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ)
    (hj : j ≤ p / 2) :
    ((2 * j).choose j : ℤ) ^ 2 ≡
      (-16 : ℤ) ^ j * ((p / 2).choose j : ℤ) * ((p / 2 + j).choose j : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  induction j with
  | zero => simp [Int.ModEq.refl]
  | succ j ih =>
    have hih := ih (by omega)
    have hjp : j + 1 < p := by omega
    have hj_coprime : IsCoprime (((j + 1 : ℕ) : ℤ) ^ 2) ((p : ℤ) ^ 2) := by
      have hc : Nat.Coprime ((j + 1) ^ 2) (p ^ 2) :=
        Nat.Coprime.pow 2 2
          (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hjp)).symm
      exact_mod_cast hc.isCoprime
    apply modEq_cancel_left_of_coprime hj_coprime
    have hL : (((j + 1 : ℕ) : ℤ) ^ 2) * ((2 * (j + 1)).choose (j + 1) : ℤ) ^ 2 =
        4 * (2 * (j : ℤ) + 1) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
      have hz : (((j + 1 : ℕ) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ)) =
          2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ) := by
        exact_mod_cast central_choose_succ_mul j
      calc (((j + 1 : ℕ) : ℤ) ^ 2) * ((2 * (j + 1)).choose (j + 1) : ℤ) ^ 2
          = (((j + 1 : ℕ) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ)) ^ 2 := by ring
        _ = (2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hz]
        _ = 4 * (2 * (j : ℤ) + 1) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by ring
    have hR : (((j + 1 : ℕ) : ℤ) ^ 2) *
        ((-16 : ℤ) ^ (j + 1) * (h.choose (j + 1) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ)) =
        (-4 : ℤ) * (4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1)) *
          ((-16 : ℤ) ^ j * (h.choose j : ℤ) * ((h + j).choose j : ℤ)) := by
      have h1 : (j + 1) * h.choose (j + 1) = (h - j) * h.choose j := by
        have := Nat.choose_succ_right_eq h j; linarith
      have h2 : (j + 1) * (h + j + 1).choose (j + 1) = (h + j + 1) * (h + j).choose j :=
        mul_choose_succ (h + j) j
      have hz1 : ((j + 1 : ℕ) : ℤ) * (h.choose (j + 1) : ℤ) = ((h : ℤ) - (j : ℤ)) * (h.choose j : ℤ) := by
        have hq : (((j + 1) * h.choose (j + 1) : ℕ) : ℤ) = (((h - j) * h.choose j : ℕ) : ℤ) := by
          exact_mod_cast h1
        push_cast [Nat.cast_sub (show j ≤ h by omega)] at hq; exact hq
      have hz2 : ((j + 1 : ℕ) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ) =
          ((h : ℤ) + (j : ℤ) + 1) * ((h + j).choose j : ℤ) := by
        rw [show h + (j + 1) = h + j + 1 by omega]
        have hq : (((j + 1) * (h + j + 1).choose (j + 1) : ℕ) : ℤ) =
            (((h + j + 1) * (h + j).choose j : ℕ) : ℤ) := by exact_mod_cast h2
        push_cast at hq; exact hq
      rw [pow_succ (-16 : ℤ) j]
      calc (((j + 1 : ℕ) : ℤ) ^ 2) *
            ((-16 : ℤ) ^ j * (-16) * (h.choose (j + 1) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ))
          = (-16 : ℤ) * (-16 : ℤ) ^ j *
              (((j + 1 : ℕ) : ℤ) * (h.choose (j + 1) : ℤ)) *
              (((j + 1 : ℕ) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ)) := by ring
        _ = (-16 : ℤ) * (-16 : ℤ) ^ j *
              (((h : ℤ) - (j : ℤ)) * (h.choose j : ℤ)) *
              (((h : ℤ) + (j : ℤ) + 1) * ((h + j).choose j : ℤ)) := by rw [hz1, hz2]
        _ = (-4 : ℤ) * (4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1)) *
              ((-16 : ℤ) ^ j * (h.choose j : ℤ) * ((h + j).choose j : ℤ)) := by ring
    have hquad : 4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1) ≡
        -((2 * (j : ℤ) + 1) ^ 2) [ZMOD (p : ℤ) ^ 2] := by
      have hpz : (2 * (h : ℤ) + 1) = (p : ℤ) := by exact_mod_cast h2h
      rw [Int.modEq_iff_dvd]
      refine ⟨-1, ?_⟩
      linear_combination (-(p : ℤ) - (2 * (h : ℤ) + 1)) * hpz
    rw [hL, hR]
    have h1 := hih.mul_left (4 * (2 * (j : ℤ) + 1) ^ 2)
    have h2 : (-4 : ℤ) * (4 * ((h : ℤ) - (j : ℤ)) * ((h : ℤ) + (j : ℤ) + 1)) ≡
        4 * (2 * (j : ℤ) + 1) ^ 2 [ZMOD (p : ℤ) ^ 2] := by
      simpa [mul_neg, neg_neg] using hquad.mul_left (-4 : ℤ)
    exact h1.trans (h2.symm.mul_right _)

/-! ### Part 3: The quadratic extension $R[\sqrt{-7}]$ and Hasse-Landen transformation -/

@[ext]
private structure QuadNeg7 (R : Type*) where
  re : R
  im : R

namespace QuadNeg7

section Ring

variable {R : Type*} [CommRing R]

instance : Zero (QuadNeg7 R) := ⟨⟨0, 0⟩⟩
instance : One (QuadNeg7 R) := ⟨⟨1, 0⟩⟩
instance : Add (QuadNeg7 R) := ⟨fun a b => ⟨a.re + b.re, a.im + b.im⟩⟩
instance : Neg (QuadNeg7 R) := ⟨fun a => ⟨-a.re, -a.im⟩⟩
instance : Sub (QuadNeg7 R) := ⟨fun a b => ⟨a.re - b.re, a.im - b.im⟩⟩
instance : Mul (QuadNeg7 R) :=
  ⟨fun a b => ⟨a.re * b.re - 7 * a.im * b.im, a.re * b.im + a.im * b.re⟩⟩
instance : NatCast (QuadNeg7 R) := ⟨fun n => ⟨n, 0⟩⟩
instance : IntCast (QuadNeg7 R) := ⟨fun z => ⟨z, 0⟩⟩

@[simp] lemma zero_re : (0 : QuadNeg7 R).re = 0 := rfl
@[simp] lemma zero_im : (0 : QuadNeg7 R).im = 0 := rfl
@[simp] lemma one_re : (1 : QuadNeg7 R).re = 1 := rfl
@[simp] lemma one_im : (1 : QuadNeg7 R).im = 0 := rfl
@[simp] lemma add_re (a b : QuadNeg7 R) : (a + b).re = a.re + b.re := rfl
@[simp] lemma add_im (a b : QuadNeg7 R) : (a + b).im = a.im + b.im := rfl
@[simp] lemma neg_re (a : QuadNeg7 R) : (-a).re = -a.re := rfl
@[simp] lemma neg_im (a : QuadNeg7 R) : (-a).im = -a.im := rfl
@[simp] lemma sub_re (a b : QuadNeg7 R) : (a - b).re = a.re - b.re := rfl
@[simp] lemma sub_im (a b : QuadNeg7 R) : (a - b).im = a.im - b.im := rfl
@[simp] lemma mul_re (a b : QuadNeg7 R) : (a * b).re = a.re * b.re - 7 * a.im * b.im := rfl
@[simp] lemma mul_im (a b : QuadNeg7 R) : (a * b).im = a.re * b.im + a.im * b.re := rfl
@[simp] lemma natCast_re (n : ℕ) : (n : QuadNeg7 R).re = n := rfl
@[simp] lemma natCast_im (n : ℕ) : (n : QuadNeg7 R).im = 0 := rfl
@[simp] lemma intCast_re (z : ℤ) : (z : QuadNeg7 R).re = z := rfl
@[simp] lemma intCast_im (z : ℤ) : (z : QuadNeg7 R).im = 0 := rfl

instance : CommRing (QuadNeg7 R) where
  add_assoc a b c := by ext <;> simp [add_assoc]
  zero_add a := by ext <;> simp
  add_zero a := by ext <;> simp
  nsmul := nsmulRec
  add_comm a b := by ext <;> simp [add_comm]
  zsmul := zsmulRec
  neg_add_cancel a := by ext <;> simp
  sub_eq_add_neg a b := by ext <;> simp [sub_eq_add_neg]
  mul_assoc a b c := by ext <;> simp <;> ring
  one_mul a := by ext <;> simp
  mul_one a := by ext <;> simp
  left_distrib a b c := by ext <;> simp <;> ring
  right_distrib a b c := by ext <;> simp <;> ring
  zero_mul a := by ext <;> simp
  mul_zero a := by ext <;> simp
  mul_comm a b := by ext <;> simp <;> ring
  natCast_zero := by ext <;> simp
  natCast_succ n := by ext <;> simp
  intCast_ofNat n := by ext <;> simp
  intCast_negSucc n := by ext <;> simp [Int.negSucc_eq]

def toQuad (R : Type*) [CommRing R] : R →+* QuadNeg7 R where
  toFun r := ⟨r, 0⟩
  map_one' := rfl
  map_mul' a b := by ext <;> simp
  map_zero' := rfl
  map_add' a b := by ext <;> simp

@[simp] lemma toQuad_re (r : R) : (toQuad R r).re = r := rfl
@[simp] lemma toQuad_im (r : R) : (toQuad R r).im = 0 := rfl

lemma toQuad_ofNat (n : ℕ) [n.AtLeastTwo] :
    toQuad R (OfNat.ofNat n) = OfNat.ofNat n :=
  map_ofNat (toQuad R) n

def map {S : Type*} [CommRing S] (f : R →+* S) : QuadNeg7 R →+* QuadNeg7 S where
  toFun a := ⟨f a.re, f a.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by ext <;> simp [map_ofNat]
  map_zero' := by ext <;> simp
  map_add' a b := by ext <;> simp

@[simp] lemma map_re {S : Type*} [CommRing S] (f : R →+* S) (a : QuadNeg7 R) :
    (map f a).re = f a.re := rfl
@[simp] lemma map_im {S : Type*} [CommRing S] (f : R →+* S) (a : QuadNeg7 R) :
    (map f a).im = f a.im := rfl

def conj (R : Type*) [CommRing R] : QuadNeg7 R →+* QuadNeg7 R where
  toFun a := ⟨a.re, -a.im⟩
  map_one' := by ext <;> simp
  map_mul' a b := by (ext <;> simp); ring
  map_zero' := by ext <;> simp
  map_add' a b := by (ext <;> simp); ring

@[simp] lemma conj_re (a : QuadNeg7 R) : (conj R a).re = a.re := rfl
@[simp] lemma conj_im (a : QuadNeg7 R) : (conj R a).im = -a.im := rfl

end Ring

private lemma charP_quadNeg7 (p : ℕ) : CharP (QuadNeg7 (ZMod p)) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : (n : ZMod p) = 0 := by
      have := congrArg QuadNeg7.re hn; simpa using this
    exact (ZMod.natCast_eq_zero_iff n p).mp hre
  · intro hdvd
    ext
    · simp [(ZMod.natCast_eq_zero_iff n p).mpr hdvd]
    · simp

private lemma mul_eq_zero_of_not_isSquare (p : ℕ) [Fact p.Prime]
    (hnsq : ¬ IsSquare (-7 : ZMod p)) {a b : QuadNeg7 (ZMod p)} (hab : a * b = 0) :
    a = 0 ∨ b = 0 := by
  by_cases ha : a = 0
  · exact Or.inl ha
  · right
    have hnorm : a.re ^ 2 + 7 * a.im ^ 2 ≠ 0 := by
      intro h0
      by_cases him : a.im = 0
      · rw [him] at h0
        have hre0 : a.re = 0 := by simpa using h0
        exact ha (by ext <;> assumption)
      · apply hnsq
        refine ⟨a.re * a.im⁻¹, ?_⟩
        have h1 : a.re ^ 2 = -7 * a.im ^ 2 := by linear_combination h0
        have him2 : a.im ^ 2 ≠ 0 := pow_ne_zero 2 him
        calc (-7 : ZMod p) = (-7 * a.im ^ 2) * (a.im ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ him2, mul_one]
          _ = a.re ^ 2 * (a.im ^ 2)⁻¹ := by rw [← h1]
          _ = (a.re * a.im⁻¹) * (a.re * a.im⁻¹) := by rw [sq, sq, mul_inv]; ring
    set conj_a : QuadNeg7 (ZMod p) := ⟨a.re, -a.im⟩
    have hmul : conj_a * a = toQuad (ZMod p) (a.re ^ 2 + 7 * a.im ^ 2) := by
      ext
      · simp only [mul_re, toQuad_re, conj_a]; ring
      · simp only [mul_im, toQuad_im, conj_a]; ring
    have hzero : toQuad (ZMod p) (a.re ^ 2 + 7 * a.im ^ 2) * b = 0 := by
      rw [← hmul, mul_assoc, hab, mul_zero]
    ext
    · have h := congrArg QuadNeg7.re hzero
      simp only [mul_re, toQuad_re, toQuad_im, mul_zero, zero_mul, sub_zero, zero_re] at h
      exact (mul_eq_zero.mp h).resolve_left hnorm
    · have h := congrArg QuadNeg7.im hzero
      simp only [mul_im, toQuad_re, toQuad_im, zero_mul, add_zero, zero_im] at h
      exact (mul_eq_zero.mp h).resolve_left hnorm

private lemma frobenius_eq_conj (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hneg7 : (-7 : ZMod p) ^ (p / 2) = -1) (x : QuadNeg7 (ZMod p)) :
    x ^ p = ⟨x.re, -x.im⟩ := by
  have : CharP (QuadNeg7 (ZMod p)) p := charP_quadNeg7 p
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have h2h : 2 * (p / 2) + 1 = p := by omega
  have hx : x = toQuad (ZMod p) x.re + toQuad (ZMod p) x.im * ⟨0, 1⟩ := by ext <;> simp
  have hto_pow : ∀ c : ZMod p, (toQuad (ZMod p) c) ^ p = toQuad (ZMod p) c := fun c => by
    rw [← map_pow, ZMod.pow_card]
  have hs_sq : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ 2 = toQuad (ZMod p) (-7) := by ext <;> simp [sq]
  have hs_pow : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ p = ⟨0, -1⟩ := by
    have hstep : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ p = (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ (2 * (p / 2) + 1) :=
      congrArg ((⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ ·) h2h.symm
    rw [hstep, pow_succ, pow_mul, hs_sq, ← map_pow, hneg7]
    ext <;> simp
  rw [hx, add_pow_char, mul_pow, hto_pow, hto_pow, hs_pow]
  ext <;> simp

end QuadNeg7

private noncomputable def hassePoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range (p / 2 + 1), C (((p / 2).choose k : ZMod p) ^ 2) * X ^ k

private lemma choose_p_sub_one_sub_mod_p (p : ℕ) [Fact p.Prime] (a b : ℕ) (hab : a + b < p) :
    ((p - 1 - a).choose b : ZMod p) = (-1 : ZMod p) ^ b * ((a + b).choose b : ZMod p) := by
  have hp : p.Prime := Fact.out
  induction b with
  | zero => simp
  | succ b ih =>
    have hih := ih (by omega)
    have hbp : b + 1 < p := by omega
    have hb_ne : ((b + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos b) hbp ((ZMod.natCast_eq_zero_iff (b + 1) p).mp h0)
    apply mul_left_cancel₀ hb_ne
    have h1 : ((b + 1 : ℕ) : ZMod p) * ((p - 1 - a).choose (b + 1) : ZMod p) =
        (((p - 1 - a - b : ℕ) : ZMod p)) * ((p - 1 - a).choose b : ZMod p) := by
      have hnat : (b + 1) * (p - 1 - a).choose (b + 1) = (p - 1 - a - b) * (p - 1 - a).choose b := by
        have := Nat.choose_succ_right_eq (p - 1 - a) b; linarith
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
    have h2 : ((b + 1 : ℕ) : ZMod p) * ((a + (b + 1)).choose (b + 1) : ZMod p) =
        (((a + b + 1 : ℕ) : ZMod p)) * ((a + b).choose b : ZMod p) := by
      rw [show a + (b + 1) = (a + b) + 1 by omega]
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) (mul_choose_succ (a + b) b)
    have hsub_mod : ((p - 1 - a - b : ℕ) : ZMod p) = -(((a + b + 1 : ℕ) : ZMod p)) := by
      have hz : (((p - 1 - a - b) + (a + b + 1) : ℕ) : ZMod p) = 0 := by
        rw [show (p - 1 - a - b) + (a + b + 1) = p by omega, ZMod.natCast_self]
      rw [Nat.cast_add] at hz; linear_combination hz
    rw [h1, hsub_mod, hih, pow_succ]
    calc -((a + b + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ b * ((a + b).choose b : ZMod p))
        = (-1 : ZMod p) ^ b * (-1 : ZMod p) * (((a + b + 1 : ℕ) : ZMod p) * ((a + b).choose b : ZMod p)) := by ring
      _ = (-1 : ZMod p) ^ b * (-1 : ZMod p) * (((b + 1 : ℕ) : ZMod p) * ((a + (b + 1)).choose (b + 1) : ZMod p)) := by
            rw [← h2]
      _ = ((b + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ b * (-1 : ZMod p) * ((a + (b + 1)).choose (b + 1) : ZMod p)) := by
            ring

private lemma choose_half_mul_four_pow_mod_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (k : ℕ)
    (hk : k ≤ p / 2) :
    ((p / 2).choose k : ZMod p) * (4 : ZMod p) ^ k =
      (-1 : ZMod p) ^ k * ((2 * k).choose k : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  induction k with
  | zero => simp
  | succ k ih =>
    have hih := ih (by omega)
    have hkp : k + 1 < p := by omega
    have hk_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hkp ((ZMod.natCast_eq_zero_iff (k + 1) p).mp h0)
    apply mul_left_cancel₀ hk_ne
    have h1 : ((k + 1 : ℕ) : ZMod p) * (h.choose (k + 1) : ZMod p) =
        ((h - k : ℕ) : ZMod p) * (h.choose k : ZMod p) := by
      have hnat : (k + 1) * h.choose (k + 1) = (h - k) * h.choose k := by
        have := Nat.choose_succ_right_eq h k; linarith
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
    have h2 : ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) =
        2 * (2 * (k : ZMod p) + 1) * ((2 * k).choose k : ZMod p) := by
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ZMod p) (central_choose_succ_mul k)
    have h4sub : (4 : ZMod p) * ((h - k : ℕ) : ZMod p) = -(2 * (2 * (k : ZMod p) + 1)) := by
      have hz : ((2 * (h - k) + (2 * k + 1) : ℕ) : ZMod p) = 0 := by
        rw [show 2 * (h - k) + (2 * k + 1) = p by omega, ZMod.natCast_self]
      push_cast at hz; linear_combination 2 * hz
    rw [pow_succ (4 : ZMod p) k, pow_succ (-1 : ZMod p) k]
    calc ((k + 1 : ℕ) : ZMod p) * ((h.choose (k + 1) : ZMod p) * ((4 : ZMod p) ^ k * 4))
        = (4 : ZMod p) * (((k + 1 : ℕ) : ZMod p) * (h.choose (k + 1) : ZMod p)) * (4 : ZMod p) ^ k := by ring
      _ = ((4 : ZMod p) * ((h - k : ℕ) : ZMod p)) * ((h.choose k : ZMod p) * (4 : ZMod p) ^ k) := by
            rw [h1]; ring
      _ = -(2 * (2 * (k : ZMod p) + 1)) * ((-1 : ZMod p) ^ k * ((2 * k).choose k : ZMod p)) := by
            rw [h4sub, hih]
      _ = (-1 : ZMod p) ^ k * (-1 : ZMod p) * (2 * (2 * (k : ZMod p) + 1) * ((2 * k).choose k : ZMod p)) := by
            ring
      _ = (-1 : ZMod p) ^ k * (-1 : ZMod p) * (((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p)) := by
            rw [← h2]
      _ = ((k + 1 : ℕ) : ZMod p) * ((-1 : ZMod p) ^ k * (-1 : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p)) := by
            ring

private lemma hassePoly_landen (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ k ∈ Finset.range (p / 2 + 1),
      C (((p / 2).choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k) * X ^ k *
        (1 + X) ^ (2 * (p / 2) - 2 * k) =
      (hassePoly p).comp (X ^ 2) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  have hcoeff_lhs : ∀ m : ℕ,
      (∑ k ∈ Finset.range (h + 1),
        C ((h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k) * X ^ k *
          (1 + X) ^ (2 * h - 2 * k)).coeff m =
      ∑ k ∈ Finset.range (h + 1),
        if k ≤ m then
          (h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * ((2 * h - 2 * k).choose (m - k) : ZMod p)
        else 0 := by
    intro m; rw [finsetSum_coeff]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, coeff_C_mul, coeff_X_pow_mul']
    by_cases hkm : k ≤ m
    · simp only [hkm, ↓reduceIte]
      have hpow : ((1 + X : Polynomial (ZMod p)) ^ (2 * h - 2 * k)).coeff (m - k) =
          ((2 * h - 2 * k).choose (m - k) : ZMod p) := by
        have hmap_pow : ((1 + X : Polynomial ℤ) ^ (2 * h - 2 * k)).map (Int.castRingHom (ZMod p)) =
            (1 + X : Polynomial (ZMod p)) ^ (2 * h - 2 * k) := by simp
        rw [← hmap_pow, coeff_map, coeff_one_add_X_pow]
        simp only [Int.coe_castRingHom, Int.cast_natCast]
      rw [hpow]
    · simp [hkm]
  have hcoeff_rhs : ∀ m : ℕ,
      ((hassePoly p).comp (X ^ 2)).coeff m =
        if m % 2 = 0 ∧ m / 2 ≤ h then ((h.choose (m / 2) : ZMod p) ^ 2) else 0 := by
    intro m; unfold hassePoly; rw [Polynomial.sum_comp, finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.range (h + 1),
        ((C ((h.choose k : ZMod p) ^ 2) * X ^ k).comp (X ^ 2)).coeff m =
          if 2 * k = m then ((h.choose k : ZMod p) ^ 2) else 0 := by
      intro k _
      simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
      by_cases hkm : 2 * k = m
      · subst hkm; simp
      · have hne : m ≠ 2 * k := Ne.symm hkm; simp [hkm, hne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m % 2 = 0 ∧ m / 2 ≤ h
    · simp only [hm, and_self, ↓reduceIte]
      have hsum : ∑ k ∈ Finset.range (h + 1),
          (if 2 * k = m then (h.choose k : ZMod p) ^ 2 else 0) =
          ∑ k ∈ Finset.range (h + 1),
          (if k = m / 2 then (h.choose (m / 2) : ZMod p) ^ 2 else 0) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        by_cases hkeq : k = m / 2
        · subst hkeq; simp [show 2 * (m / 2) = m by omega]
        · simp [hkeq, show 2 * k ≠ m by omega]
      rw [hsum, Finset.sum_ite_eq' (Finset.range (h + 1)) (m / 2)]
      simp [Finset.mem_range, hm.2]
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp [show 2 * k ≠ m by omega]
  have hle_h : ∀ m ≤ h,
      (∑ k ∈ Finset.range (h + 1),
        if k ≤ m then
          (h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * ((2 * h - 2 * k).choose (m - k) : ZMod p)
        else 0) =
      if m % 2 = 0 ∧ m / 2 ≤ h then ((h.choose (m / 2) : ZMod p) ^ 2) else 0 := by
    intro m hmh
    have h4ne : (4 : ZMod p) ^ m ≠ 0 := by
      refine pow_ne_zero m fun h0 => ?_
      have hdvd := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
      have h2 : p ∣ 2 := (hp.dvd_mul.mp (by simpa [show 4 = 2 * 2 by decide] using hdvd)).elim id id
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    apply mul_left_cancel₀ h4ne
    rw [show h + 1 = (m + 1) + (h - m) by omega, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range (h - m),
        (if m + 1 + x ≤ m then
          (h.choose (m + 1 + x) : ZMod p) ^ 2 * (4 : ZMod p) ^ (m + 1 + x) *
            ((2 * h - 2 * (m + 1 + x)).choose (m - (m + 1 + x)) : ZMod p)
        else 0) = 0 := by
      apply Finset.sum_eq_zero; intro x _; simp [show ¬ m + 1 + x ≤ m by omega]
    rw [hz, add_zero, Finset.mul_sum]
    have hterm_m : ∀ k ∈ Finset.range (m + 1),
        (4 : ZMod p) ^ m *
          (if k ≤ m then
            (h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * ((2 * h - 2 * k).choose (m - k) : ZMod p)
          else 0) =
        (-1 : ZMod p) ^ m *
          (((m.choose k * (m + k).choose k * (2 * k).choose k : ℕ) : ZMod p) *
            (4 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ k) := by
      intro k hk
      have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkh : k ≤ h := by omega
      simp only [hkm, ↓reduceIte]
      have hhalf := choose_half_mul_four_pow_mod_p p hp2 k hkh
      have hhalf_sq : (h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * (4 : ZMod p) ^ k =
          ((2 * k).choose k : ZMod p) ^ 2 := by
        have hsq := congrArg (fun x : ZMod p => x ^ 2) hhalf
        have hneg : ((-1 : ZMod p) ^ k) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
        rw [mul_pow, mul_pow, hneg, one_mul] at hsq
        linear_combination hsq
      have hsub_p : ((2 * h - 2 * k).choose (m - k) : ZMod p) =
          (-1 : ZMod p) ^ (m - k) * ((m + k).choose (2 * k) : ZMod p) := by
        rw [show 2 * h - 2 * k = p - 1 - 2 * k by omega,
          choose_p_sub_one_sub_mod_p p (2 * k) (m - k) (by omega),
          show 2 * k + (m - k) = m + k by omega]
        have hsym : (m + k).choose (m - k) = (m + k).choose (2 * k) := by
          have hs := Nat.choose_symm (show m - k ≤ m + k by omega)
          rw [show m + k - (m - k) = 2 * k by omega] at hs; exact hs.symm
        rw [hsym]
      have hcomb : ((m + k).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) =
          (m.choose k : ZMod p) * ((m + k).choose k : ZMod p) := by
        have hnat : (m + k).choose (2 * k) * (2 * k).choose k = (m + k).choose k * m.choose k := by
          have h1 := Nat.choose_mul (n := m + k) (show k ≤ 2 * k by omega)
          rw [show m + k - k = m by omega, show 2 * k - k = k by omega] at h1; exact h1
        have hz_comb : (((m + k).choose (2 * k) * (2 * k).choose k : ℕ) : ZMod p) =
            (((m + k).choose k * m.choose k : ℕ) : ZMod p) :=
          congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hz_comb; linear_combination hz_comb
      have h4split : (4 : ZMod p) ^ m = (4 : ZMod p) ^ (m - k) * (4 : ZMod p) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      have hneg_split : (-1 : ZMod p) ^ (m - k) = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := by
        have hsq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by rw [← mul_pow]; norm_num
        calc (-1 : ZMod p) ^ (m - k)
            = (-1 : ZMod p) ^ (m - k) * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by rw [hsq, mul_one]
          _ = ((-1 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k := by ring
          _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
      rw [h4split, hsub_p, hneg_split]; push_cast
      calc (4 : ZMod p) ^ (m - k) * (4 : ZMod p) ^ k *
            ((h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k *
              ((-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * ((m + k).choose (2 * k) : ZMod p)))
          = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * (4 : ZMod p) ^ (m - k) *
              ((h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * (4 : ZMod p) ^ k) *
              ((m + k).choose (2 * k) : ZMod p) := by ring
        _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * (4 : ZMod p) ^ (m - k) *
              ((2 * k).choose k : ZMod p) ^ 2 * ((m + k).choose (2 * k) : ZMod p) := by rw [hhalf_sq]
        _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * (4 : ZMod p) ^ (m - k) *
              ((2 * k).choose k : ZMod p) *
              (((m + k).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p)) := by ring
        _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * (4 : ZMod p) ^ (m - k) *
              ((2 * k).choose k : ZMod p) *
              ((m.choose k : ZMod p) * ((m + k).choose k : ZMod p)) := by rw [hcomb]
        _ = (-1 : ZMod p) ^ m *
              ((m.choose k : ZMod p) * ((m + k).choose k : ZMod p) * ((2 * k).choose k : ZMod p) *
                (4 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ k) := by ring
    rw [Finset.sum_congr rfl hterm_m, ← Finset.mul_sum]
    have hcl0 : (((intLegendre m).eval 0 : ℤ) : ZMod p) ^ 2 =
        ∑ k ∈ Finset.range (m + 1),
          ((m.choose k * (m + k).choose k * (2 * k).choose k : ℕ) : ZMod p) *
            (4 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ k := by
      have he := congrArg (fun R : Polynomial ℤ => ((R.eval 0 : ℤ) : ZMod p)) (clausen_legendre_int m)
      simp only [eval_pow, eval_finsetSum, eval_mul, eval_C, eval_sub, eval_X, eval_one,
        zero_pow (show 2 ≠ 0 by decide), zero_sub, Int.cast_pow, Int.cast_sum, Int.cast_mul,
        Int.cast_natCast, Int.cast_neg, Int.cast_one, Int.cast_ofNat] at he
      exact he
    rw [← hcl0]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm2r : m = 2 * r := by omega
      subst hm2r
      have hrle : r ≤ h := by omega
      simp only [show (2 * r) % 2 = 0 by omega, show (2 * r) / 2 = r by omega, hrle,
        and_self, ↓reduceIte]
      rw [intLegendre_eval_zero_even r]; push_cast
      have hneg1 : (-1 : ZMod p) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      have hneg2 : ((-1 : ZMod p) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
      rw [hneg1, one_mul, mul_pow, hneg2, one_mul]
      have hsq := congrArg (fun x : ZMod p => x ^ 2) (choose_half_mul_four_pow_mod_p p hp2 r hrle)
      rw [mul_pow, mul_pow, hneg2, one_mul, ← pow_mul, mul_comm r 2] at hsq
      change ((2 * r).choose r : ZMod p) ^ 2 = (4 : ZMod p) ^ (2 * r) * ((p / 2).choose r : ZMod p) ^ 2
      linear_combination -hsq
    · subst hr
      simp only [show ¬ ((2 * r + 1) % 2 = 0 ∧ (2 * r + 1) / 2 ≤ h) by omega, ↓reduceIte,
        mul_zero, intLegendre_eval_zero_odd r, Int.cast_zero, zero_pow (show 2 ≠ 0 by decide)]
  ext m
  rw [hcoeff_lhs m, hcoeff_rhs m]
  by_cases hmh : m ≤ h
  · exact hle_h m hmh
  · by_cases hm2h : m ≤ 2 * h
    · have hmir_le : 2 * h - m ≤ h := by omega
      have hl_pal :
          (∑ k ∈ Finset.range (h + 1),
            if k ≤ m then
              (h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * ((2 * h - 2 * k).choose (m - k) : ZMod p)
            else 0) =
          (∑ k ∈ Finset.range (h + 1),
            if k ≤ 2 * h - m then
              (h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * ((2 * h - 2 * k).choose ((2 * h - m) - k) : ZMod p)
            else 0) := by
        refine Finset.sum_congr rfl fun k hk => ?_
        have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk1 : k ≤ 2 * h - m
        · have hk2 : k ≤ m := by omega
          simp only [hk1, hk2, ↓reduceIte]
          have hsym := Nat.choose_symm (n := 2 * h - 2 * k) (k := m - k) (by omega)
          rw [show 2 * h - 2 * k - (m - k) = 2 * h - m - k by omega] at hsym; rw [hsym]
        · simp only [hk1, ↓reduceIte]
          by_cases hk2 : k ≤ m
          · simp only [hk2, ↓reduceIte]
            rw [Nat.choose_eq_zero_of_lt (show 2 * h - 2 * k < m - k by omega), Nat.cast_zero, mul_zero]
          · simp [hk2]
      rw [hl_pal, hle_h (2 * h - m) hmir_le]
      by_cases hpar : m % 2 = 0
      · simp only [show m % 2 = 0 ∧ m / 2 ≤ h by omega,
          show (2 * h - m) % 2 = 0 ∧ (2 * h - m) / 2 ≤ h by omega, and_self, ↓reduceIte]
        rw [show (2 * h - m) / 2 = h - m / 2 by omega, Nat.choose_symm (by omega)]
      · simp [show ¬ (m % 2 = 0 ∧ m / 2 ≤ h) by omega,
          show ¬ ((2 * h - m) % 2 = 0 ∧ (2 * h - m) / 2 ≤ h) by omega]
    · simp only [show ¬ (m % 2 = 0 ∧ m / 2 ≤ h) by omega, ↓reduceIte]
      apply Finset.sum_eq_zero; intro k hk
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkm : k ≤ m
      · simp only [hkm, ↓reduceIte]
        rw [Nat.choose_eq_zero_of_lt (show 2 * h - 2 * k < m - k by omega), Nat.cast_zero, mul_zero]
      · simp [hkm]

/-! ### Part 4: Vanishing of `intLegendre h (3 √(-7))` mod `p` and `p^2 ∣ halfS0 p` -/

private lemma intLegendre_eval_3sqrtNeg7_eq_zero (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (hneg7_leg : legendreSym p (-7) = -1) :
    (intLegendre (p / 2)).eval₂
      ((QuadNeg7.toQuad (ZMod p)).comp (Int.castRingHom (ZMod p)))
      (⟨0, 3⟩ : QuadNeg7 (ZMod p)) = 0 := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  have hneg7_pow : (-7 : ZMod p) ^ h = -1 := by
    have h1 := legendreSym.eq_pow p (-7)
    rw [hneg7_leg] at h1
    simpa [h] using h1.symm
  have hneg7_nsq : ¬ IsSquare (-7 : ZMod p) := by
    simpa using (legendreSym.eq_neg_one_iff p).mp hneg7_leg
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp ((ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)))
  set inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  let pi : QuadNeg7 (ZMod p) := ⟨inv2, inv2⟩
  let su : QuadNeg7 (ZMod p) := ⟨-3 * inv2 ^ 3, inv2 ^ 3⟩
  let u0 : QuadNeg7 (ZMod p) := ⟨inv2 ^ 5, -3 * inv2 ^ 5⟩
  have hsu_sq : su ^ 2 = u0 := by
    ext
    · simp only [sq, QuadNeg7.mul_re, su, u0]; linear_combination inv2 ^ 5 * h2inv
    · simp only [sq, QuadNeg7.mul_im, su, u0]; linear_combination -3 * inv2 ^ 5 * h2inv
  have h4su : (4 : QuadNeg7 (ZMod p)) * su = pi ^ 2 := by
    have h4q : (4 : QuadNeg7 (ZMod p)) = ⟨4, 0⟩ := by rw [← QuadNeg7.toQuad_ofNat]; rfl
    rw [h4q]
    have h22 : (4 : ZMod p) * inv2 ^ 3 = inv2 := by
      calc (4 : ZMod p) * inv2 ^ 3 = ((2 : ZMod p) * inv2) ^ 2 * inv2 := by ring
        _ = inv2 := by rw [h2inv, one_pow, one_mul]
    have h23 : (2 : ZMod p) * inv2 ^ 2 = inv2 := by
      calc (2 : ZMod p) * inv2 ^ 2 = ((2 : ZMod p) * inv2) * inv2 := by ring
        _ = inv2 := by rw [h2inv, one_mul]
    ext
    · simp only [sq, QuadNeg7.mul_re, su, pi]; linear_combination -3 * h22 + 3 * h23
    · simp only [sq, QuadNeg7.mul_im, zero_mul, add_zero, su, pi]; linear_combination h22 - h23
  have hlanden_rel : (1 + su) ^ 2 = 4 * su * u0 := by
    have h4q : (4 : QuadNeg7 (ZMod p)) = ⟨4, 0⟩ := by rw [← QuadNeg7.toQuad_ofNat]; rfl
    rw [h4q]
    have h23 : (2 : ZMod p) ^ 3 * inv2 ^ 3 = 1 := by rw [← mul_pow, h2inv, one_pow]
    have h26 : (2 : ZMod p) ^ 6 * inv2 ^ 6 = 1 := by rw [← mul_pow, h2inv, one_pow]
    have h4_8 : (4 : ZMod p) * inv2 ^ 8 = inv2 ^ 6 := by
      calc (4 : ZMod p) * inv2 ^ 8 = ((2 : ZMod p) * inv2) ^ 2 * inv2 ^ 6 := by ring
        _ = inv2 ^ 6 := by rw [h2inv, one_pow, one_mul]
    ext
    · simp only [sq, QuadNeg7.add_re, QuadNeg7.add_im, QuadNeg7.mul_re, QuadNeg7.mul_im,
        QuadNeg7.one_re, QuadNeg7.one_im, zero_mul, add_zero, su, u0]
      linear_combination -h26 + 6 * inv2 ^ 3 * h23 - 18 * h4_8
    · simp only [sq, QuadNeg7.add_re, QuadNeg7.add_im, QuadNeg7.mul_re, QuadNeg7.mul_im,
        QuadNeg7.one_re, QuadNeg7.one_im, zero_mul, add_zero, su, u0]
      linear_combination -2 * inv2 ^ 3 * h23 - 10 * h4_8
  -- Step 1: H_h(u0) = 0 via Landen + Frobenius
  set H0 : QuadNeg7 (ZMod p) := (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u0
  have hH0_fixed : H0 = (4 * su) ^ h * H0 := by
    have hL := congrArg (Polynomial.eval₂ (QuadNeg7.toQuad (ZMod p)) su) (hassePoly_landen p hp2)
    rw [eval₂_comp, eval₂_pow, eval₂_X, hsu_sq, eval₂_finsetSum] at hL
    have hterm : ∀ k ∈ Finset.range (h + 1),
        (C ((h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k) * X ^ k *
          (1 + X) ^ (2 * h - 2 * k)).eval₂ (QuadNeg7.toQuad (ZMod p)) su =
        (4 * su) ^ h * (QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * u0 ^ (h - k)) := by
      intro k hk
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_add, eval₂_one, map_mul]
      rw [map_pow (QuadNeg7.toQuad (ZMod p)) 4 k, QuadNeg7.toQuad_ofNat,
        show 2 * h - 2 * k = 2 * (h - k) by omega, pow_mul, hlanden_rel, mul_pow, mul_pow]
      have hpow_split : (4 * su) ^ k * (4 * su) ^ (h - k) = (4 * su) ^ h := by
        rw [← pow_add, Nat.add_sub_cancel' hkh]
      calc QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * (4 : QuadNeg7 (ZMod p)) ^ k *
            su ^ k * ((4 : QuadNeg7 (ZMod p)) ^ (h - k) * su ^ (h - k) * u0 ^ (h - k))
          = ((4 * su) ^ k * (4 * su) ^ (h - k)) *
              (QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * u0 ^ (h - k)) := by
              rw [mul_pow, mul_pow]; ring
        _ = (4 * su) ^ h *
              (QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * u0 ^ (h - k)) := by
              rw [hpow_split]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum] at hL
    have hreflect : ∑ k ∈ Finset.range (h + 1),
        QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * u0 ^ (h - k) = H0 := by
      simp only [H0, hassePoly, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
      rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show h + 1 - 1 - k = h - k by omega, show h - (h - k) = k by omega, Nat.choose_symm hkh]
    rw [hreflect] at hL; exact hL.symm
  have hH0_zero : H0 = 0 := by
    have hmul : pi * H0 = pi ^ p * H0 := by
      calc pi * H0 = pi * ((4 * su) ^ h * H0) := by rw [← hH0_fixed]
        _ = (pi * (pi ^ 2) ^ h) * H0 := by rw [h4su]; ring
        _ = pi ^ p * H0 := by rw [← pow_mul, ← pow_succ', h2h]
    rw [QuadNeg7.frobenius_eq_conj p hp2 hneg7_pow pi] at hmul
    have hdiff : (pi - ⟨pi.re, -pi.im⟩) * H0 = 0 := by linear_combination hmul
    have hne : pi - (⟨pi.re, -pi.im⟩ : QuadNeg7 (ZMod p)) ≠ 0 := by
      intro h0
      have him := congrArg QuadNeg7.im h0
      simp only [QuadNeg7.sub_im, QuadNeg7.zero_im, sub_neg_eq_add, pi] at him
      have h1 : (2 : ZMod p) * inv2 = 0 := by linear_combination him
      rw [h2inv] at h1; exact one_ne_zero h1
    exact (QuadNeg7.mul_eq_zero_of_not_isSquare p hneg7_nsq hdiff).resolve_left hne
  -- Step 2: Reflect from u0 = (1 - 3√-7)/32 to u = (1 - 3√-7)/2 via u * conj(u0) = 1!
  let u : QuadNeg7 (ZMod p) := ⟨inv2, -3 * inv2⟩
  let u0c : QuadNeg7 (ZMod p) := QuadNeg7.conj (ZMod p) u0
  have hu_mul_u0c : u * u0c = 1 := by
    have h26 : (2 : ZMod p) ^ 6 * inv2 ^ 6 = 1 := by rw [← mul_pow, h2inv, one_pow]
    ext
    · simp only [QuadNeg7.mul_re, QuadNeg7.one_re, QuadNeg7.conj_re, QuadNeg7.conj_im, u, u0c, u0]
      linear_combination h26
    · simp only [QuadNeg7.mul_im, QuadNeg7.one_im, QuadNeg7.conj_re, QuadNeg7.conj_im, u, u0c, u0]
      ring
  have hH_u0c : (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u0c = 0 := by
    have hcomm : (QuadNeg7.conj (ZMod p)).comp (QuadNeg7.toQuad (ZMod p)) = QuadNeg7.toQuad (ZMod p) := by
      ext r <;> simp
    have h := congrArg (QuadNeg7.conj (ZMod p)) hH0_zero
    rw [map_zero] at h
    have h2 : QuadNeg7.conj (ZMod p) H0 = (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u0c := by
      simp only [H0, u0c, Polynomial.hom_eval₂, hcomm]
    rw [← h2]; exact h
  have hH_u : (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u = 0 := by
    have hrec : u0c ^ h * (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u =
        (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u0c := by
      simp only [hassePoly, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, Finset.mul_sum]
      conv_rhs => rw [← Finset.sum_range_reflect]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [show h + 1 - 1 - k = h - k by omega, Nat.choose_symm hkh]
      have hsplit : u0c ^ h = u0c ^ (h - k) * u0c ^ k := by rw [← pow_add, Nat.sub_add_cancel hkh]
      calc u0c ^ h * (QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * u ^ k)
          = QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * u0c ^ (h - k) * (u * u0c) ^ k := by
              rw [hsplit, mul_pow]; ring
        _ = QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * u0c ^ (h - k) := by
              rw [hu_mul_u0c, one_pow, mul_one]
    calc (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u
        = (u * u0c) ^ h * (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u := by
            rw [hu_mul_u0c, one_pow, one_mul]
      _ = u ^ h * (u0c ^ h * (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) u) := by
            rw [mul_pow, mul_assoc]
      _ = 0 := by rw [hrec, hH_u0c, mul_zero]
  -- Step 3: Relate intLegendre h mod p to hassePoly p at (1 - X)/2
  have hpoly_eq : (intLegendre h).map (Int.castRingHom (ZMod p)) =
      C ((2 : ZMod p) ^ h) * (hassePoly p).comp (C inv2 * (1 - X)) := by
    have hbin_mod : ∀ k ≤ h, ((h + k).choose k : ZMod p) = (-1 : ZMod p) ^ k * (h.choose k : ZMod p) := by
      intro k hkh
      have h1 := choose_p_sub_one_sub_mod_p p h k (by omega)
      rw [show p - 1 - h = h by omega] at h1
      have hneg : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by rw [← mul_pow]; norm_num
      calc ((h + k).choose k : ZMod p)
          = (-1 : ZMod p) ^ k * ((-1 : ZMod p) ^ k * ((h + k).choose k : ZMod p)) := by
              rw [← mul_assoc, hneg, one_mul]
        _ = (-1 : ZMod p) ^ k * (h.choose k : ZMod p) := by rw [← h1]
    have hint_form : intLegendre h =
        ∑ m ∈ Finset.range (h + 1),
          C (((h.choose m * (h + m).choose m : ℕ) : ℤ) * (2 : ℤ) ^ (h - m)) * (X - 1) ^ m := by
      apply Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
      rw [map_intLegendre, Polynomial.map_sum]
      unfold legendrePoly legendrePolyU
      rw [Polynomial.sum_comp, Finset.smul_sum]
      refine Finset.sum_congr rfl fun m hm => ?_
      have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
      rw [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
        Polynomial.map_one, mul_comp, C_comp, pow_comp, X_comp, smul_pow, ← C_mul', ← C_mul']
      simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_pow, Int.cast_ofNat]
      have h2split : (2 : ℚ) ^ h = (2 : ℚ) ^ (h - m) * (2 : ℚ) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel hmh]
      have hcoef : (2 : ℚ) ^ h * ((h.choose m * (h + m).choose m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ m =
          ((h.choose m * (h + m).choose m : ℕ) : ℚ) * (2 : ℚ) ^ (h - m) := by
        rw [h2split, one_div, inv_pow]; field_simp
      calc C ((2 : ℚ) ^ h) * (C ((h.choose m * (h + m).choose m : ℕ) : ℚ) *
            (C ((1 / 2 : ℚ) ^ m) * (X - 1) ^ m))
          = C ((2 : ℚ) ^ h * ((h.choose m * (h + m).choose m : ℕ) : ℚ) * (1 / 2 : ℚ) ^ m) *
              (X - 1) ^ m := by simp only [map_mul]; ring
        _ = C (((h.choose m * (h + m).choose m : ℕ) : ℚ) * (2 : ℚ) ^ (h - m)) * (X - 1) ^ m := by
            rw [hcoef]
    rw [hint_form, Polynomial.map_sum]
    unfold hassePoly
    rw [Polynomial.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m hm => ?_
    have hmh : m ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
    simp only [Polynomial.map_mul, map_C, Polynomial.map_pow, Polynomial.map_sub, Polynomial.map_X,
      Polynomial.map_one, mul_comp, C_comp, pow_comp, X_comp, Int.coe_castRingHom, Int.cast_mul,
      Int.cast_natCast, Int.cast_pow, Int.cast_ofNat, Nat.cast_mul]
    rw [hbin_mod m hmh]
    have h2split : (2 : ZMod p) ^ h = (2 : ZMod p) ^ (h - m) * (2 : ZMod p) ^ m := by
      rw [← pow_add, Nat.sub_add_cancel hmh]
    have h2inv_m : (2 : ZMod p) ^ m * inv2 ^ m = 1 := by rw [← mul_pow, h2inv, one_pow]
    have hneg_sub : (1 - X : Polynomial (ZMod p)) ^ m = C ((-1 : ZMod p) ^ m) * (X - 1) ^ m := by
      have h1 : (1 - X : Polynomial (ZMod p)) = C (-1 : ZMod p) * (X - 1) := by
        simp only [map_neg, map_one]; ring
      rw [h1, mul_pow, map_pow]
    rw [h2split, mul_pow, ← map_pow, hneg_sub]
    calc C ((h.choose m : ZMod p) * ((-1 : ZMod p) ^ m * (h.choose m : ZMod p)) * (2 : ZMod p) ^ (h - m)) *
          (X - 1) ^ m
        = C ((2 : ZMod p) ^ (h - m) * ((2 : ZMod p) ^ m * inv2 ^ m) *
            (h.choose m : ZMod p) ^ 2 * (-1 : ZMod p) ^ m) * (X - 1) ^ m := by
            rw [h2inv_m]; congr 1; ring
      _ = C ((2 : ZMod p) ^ (h - m) * (2 : ZMod p) ^ m) *
            (C ((h.choose m : ZMod p) ^ 2) * (C (inv2 ^ m) * (C ((-1 : ZMod p) ^ m) * (X - 1) ^ m))) := by
            simp only [map_mul, map_pow]; ring
  have heval := congrArg (Polynomial.eval₂ (QuadNeg7.toQuad (ZMod p)) (⟨0, 3⟩ : QuadNeg7 (ZMod p))) hpoly_eq
  rw [eval₂_map] at heval
  rw [heval, eval₂_mul, eval₂_C, eval₂_comp]
  have hu_eq : (C inv2 * (1 - X)).eval₂ (QuadNeg7.toQuad (ZMod p)) (⟨0, 3⟩ : QuadNeg7 (ZMod p)) = u := by
    simp only [eval₂_mul, eval₂_C, eval₂_sub, eval₂_one, eval₂_X]
    ext <;> simp [u]
    ring
  rw [hu_eq, hH_u, mul_zero]

/-- For prime $p \ge 5$ with $p \equiv 3, 5, 6 \pmod 7$, $(-7)^{(p-1)/2} = -1$ in `ZMod p`. -/
public theorem neg7_pow_half_eq_neg_one {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    (-7 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left (by omega)
  have hleg := legendreSym_neg7_of_mod7 hp5 hp7
  have h1 := legendreSym.eq_pow p (-7)
  rw [hleg, show p / 2 = (p - 1) / 2 by omega] at h1
  simpa using h1.symm

/-- For prime $p \ge 5$ with $p \equiv 3, 5, 6 \pmod 7$, $p^2 \mid \sum_{k=0}^{(p-1)/2} \binom{2k}{k}^3$. -/
public theorem p_sq_dvd_halfS0_of_inert {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hp7 : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) :
    p ^ 2 ∣ halfS0 p := by
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have hh : h = (p - 1) / 2 := by omega
  have hleg := legendreSym_neg7_of_mod7 hp5 hp7
  set Y : QuadNeg7 (ZMod (p ^ 2)) := ⟨0, 3⟩
  set z : QuadNeg7 (ZMod (p ^ 2)) :=
    (intLegendre h).eval₂ ((QuadNeg7.toQuad (ZMod (p ^ 2))).comp (Int.castRingHom (ZMod (p ^ 2)))) Y
  -- Step 1: z maps to 0 in QuadNeg7 (ZMod p), hence (z * z).re = 0 in ZMod (p^2)
  have hcast_z : QuadNeg7.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) z = 0 := by
    have hred_hom : (QuadNeg7.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))).comp
        ((QuadNeg7.toQuad (ZMod (p ^ 2))).comp (Int.castRingHom (ZMod (p ^ 2)))) =
        (QuadNeg7.toQuad (ZMod p)).comp (Int.castRingHom (ZMod p)) := by
      ext k <;> simp
    have hmap_eval : QuadNeg7.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) z =
        (intLegendre h).eval₂
          ((QuadNeg7.toQuad (ZMod p)).comp (Int.castRingHom (ZMod p)))
          (QuadNeg7.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) Y) := by
      simp only [z, Polynomial.hom_eval₂, hred_hom]
    rw [hmap_eval]
    have hY_map : QuadNeg7.map (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) Y =
        (⟨0, 3⟩ : QuadNeg7 (ZMod p)) := by ext <;> simp [Y, map_ofNat]
    rw [hY_map]
    exact intLegendre_eval_3sqrtNeg7_eq_zero p hp2 hleg
  have hz_sq_re : (z * z).re = 0 := by
    have hre_dvd : p ∣ z.re.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1 : (z.re.val : ZMod p) =
          ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z.re := by
        conv_rhs => rw [← ZMod.natCast_zmod_val z.re]
        rw [map_natCast]
      rw [h1]
      exact congrArg QuadNeg7.re hcast_z
    have him_dvd : p ∣ z.im.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have h1 : (z.im.val : ZMod p) =
          ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) z.im := by
        conv_rhs => rw [← ZMod.natCast_zmod_val z.im]
        rw [map_natCast]
      rw [h1]
      exact congrArg QuadNeg7.im hcast_z
    obtain ⟨a, ha⟩ := hre_dvd
    obtain ⟨b, hb⟩ := him_dvd
    simp only [QuadNeg7.mul_re]
    rw [← ZMod.natCast_zmod_val z.re, ← ZMod.natCast_zmod_val z.im, ha, hb]
    push_cast
    have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    linear_combination ((a : ZMod (p ^ 2)) ^ 2 - 7 * (b : ZMod (p ^ 2)) ^ 2) * hp2_zero
  -- Step 2: By Clausen-Legendre at Y = 3√(-7) (where Y^2 - 1 = -64), (z * z).re = 4^h * halfS0 p
  have hcl_eval : (z * z).re = (4 : ZMod (p ^ 2)) ^ h * (halfS0 p : ZMod (p ^ 2)) := by
    have hsq : z * z =
        ∑ k ∈ Finset.range (h + 1),
          QuadNeg7.toQuad (ZMod (p ^ 2))
            (((h.choose k * (h + k).choose k * (2 * k).choose k : ℕ) : ZMod (p ^ 2)) *
              (4 : ZMod (p ^ 2)) ^ (h - k)) * (Y ^ 2 - 1) ^ k := by
      have hcl := congrArg
        (Polynomial.eval₂ ((QuadNeg7.toQuad (ZMod (p ^ 2))).comp (Int.castRingHom (ZMod (p ^ 2)))) Y)
        (clausen_legendre_int h)
      simp only [eval₂_pow, eval₂_finsetSum, eval₂_mul, eval₂_C, eval₂_sub, eval₂_X, eval₂_one,
        RingHom.comp_apply, Int.coe_castRingHom, Int.cast_mul, Int.cast_natCast, Int.cast_pow,
        Int.cast_ofNat] at hcl
      rw [← sq]; exact hcl
    have hY2 : Y ^ 2 - 1 = QuadNeg7.toQuad (ZMod (p ^ 2)) (-64) := by
      ext <;> simp [Y, sq]
      ring
    have hre_sum : ∀ (s : Finset ℕ) (f : ℕ → QuadNeg7 (ZMod (p ^ 2))),
        (∑ k ∈ s, f k).re = ∑ k ∈ s, (f k).re := by
      intro s f
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp [Finset.sum_insert ha, ih]
    rw [hsq, hre_sum]
    unfold halfS0
    rw [← hh, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [hY2, ← map_pow, ← map_mul, QuadNeg7.toQuad_re]
    have hcb : (((2 * k).choose k : ZMod (p ^ 2)) ^ 2) =
        (-16 : ZMod (p ^ 2)) ^ k * (h.choose k : ZMod (p ^ 2)) * ((h + k).choose k : ZMod (p ^ 2)) := by
      have hm := central_choose_sq_modEq_half p hp2 k hkh
      have hz := (ZMod.intCast_eq_intCast_iff _ _ (p ^ 2)).mpr (by exact_mod_cast hm)
      push_cast at hz; exact hz
    have h4split : (4 : ZMod (p ^ 2)) ^ h = (4 : ZMod (p ^ 2)) ^ (h - k) * (4 : ZMod (p ^ 2)) ^ k := by
      rw [← pow_add, Nat.sub_add_cancel hkh]
    have h64 : (-64 : ZMod (p ^ 2)) ^ k = (4 : ZMod (p ^ 2)) ^ k * (-16 : ZMod (p ^ 2)) ^ k := by
      rw [← mul_pow]; congr 1; ring
    push_cast
    rw [h4split, h64]
    calc (h.choose k : ZMod (p ^ 2)) * ((h + k).choose k : ZMod (p ^ 2)) * ((2 * k).choose k : ZMod (p ^ 2)) *
          (4 : ZMod (p ^ 2)) ^ (h - k) * ((4 : ZMod (p ^ 2)) ^ k * (-16 : ZMod (p ^ 2)) ^ k)
        = (4 : ZMod (p ^ 2)) ^ (h - k) * (4 : ZMod (p ^ 2)) ^ k *
            ((-16 : ZMod (p ^ 2)) ^ k * (h.choose k : ZMod (p ^ 2)) * ((h + k).choose k : ZMod (p ^ 2))) *
            ((2 * k).choose k : ZMod (p ^ 2)) := by ring
      _ = (4 : ZMod (p ^ 2)) ^ (h - k) * (4 : ZMod (p ^ 2)) ^ k *
            ((2 * k).choose k : ZMod (p ^ 2)) ^ 2 * ((2 * k).choose k : ZMod (p ^ 2)) := by rw [← hcb]
      _ = (4 : ZMod (p ^ 2)) ^ (h - k) * (4 : ZMod (p ^ 2)) ^ k * ((2 * k).choose k : ZMod (p ^ 2)) ^ 3 := by ring
  rw [hcl_eval] at hz_sq_re
  -- Cancel unit 4^h in ZMod (p^2)
  have hu4 : IsUnit ((4 : ZMod (p ^ 2)) ^ h) := by
    have hcop : Nat.Coprime 4 (p ^ 2) :=
      ((hp.coprime_iff_not_dvd.mpr fun hdvd => by
        have : p ∣ 2 := (hp.dvd_mul.mp (by simpa [show 4 = 2 * 2 by decide] using hdvd)).elim id id
        exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp this)).symm).pow_right 2
    exact ((ZMod.isUnit_iff_coprime 4 (p ^ 2)).mpr hcop).pow h
  exact (ZMod.natCast_eq_zero_iff (halfS0 p) (p ^ 2)).mp (hu4.mul_right_eq_zero.mp hz_sq_re)

end Oeis79727Conj4
