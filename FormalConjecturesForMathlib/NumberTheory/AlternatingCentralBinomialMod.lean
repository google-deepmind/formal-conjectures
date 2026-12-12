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
public import Mathlib.RingTheory.Polynomial.Pochhammer
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Supercongruences for $a(k) = \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j$

This file proves two of Zhi-Wei Sun's supercongruences for OEIS A179537:

1. **Conjecture 2:** for every prime $p \neq 7$ with $\left(\frac{p}{7}\right) = -1$,
$$
  \sum_{k=0}^{p-1} (-1)^k \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j
  \equiv 0 \pmod{p^2}.
$$
2. **Conjecture 4:** for every prime $p \neq 7$,
$$
  \sum_{k=0}^{p-1} (42k + 37) (-1)^k \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j
  \equiv p \left(21 \left(\frac{p}{7}\right) + 16\right) \pmod{p^2}.
$$
-/

@[expose] public section

namespace AlternatingCentralBinomialMod

open Polynomial Finset

/-! ### Part 1: Combinatorial identities and telescoping polynomials -/

private lemma eval_map_intCast (P : Polynomial ℤ) (a : ℤ) :
    (P.map (Int.castRingHom ℚ)).eval (a : ℚ) = ((P.eval a : ℤ) : ℚ) := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ => simp [ihP, ihQ]
  | monomial n c => simp

private lemma prime_not_dvd_factorial_of_lt {p n : ℕ} (hp : p.Prime) (h : n < p) :
    ¬ p ∣ n.factorial := by
  induction n with
  | zero =>
    simp only [Nat.factorial_zero]
    exact hp.not_dvd_one
  | succ n ih =>
    rw [Nat.factorial_succ]
    intro hdvd
    rcases hp.dvd_mul.mp hdvd with h1 | h2
    · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos n) h h1
    · exact ih (by omega) h2

private lemma modEq_cancel_left_of_coprime {a b c m : ℤ} (hc : IsCoprime c m)
    (h : c * a ≡ c * b [ZMOD m]) : a ≡ b [ZMOD m] := by
  rw [Int.modEq_iff_dvd] at h ⊢
  have h1 : m ∣ c * (b - a) := by simpa [mul_sub] using h
  exact hc.symm.dvd_of_dvd_mul_left h1

private lemma modEq_sum {ι : Type*} (s : Finset ι) (f g : ι → ℤ) (m : ℤ)
    (h : ∀ i ∈ s, f i ≡ g i [ZMOD m]) :
    ∑ i ∈ s, f i ≡ ∑ i ∈ s, g i [ZMOD m] := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [Int.ModEq.refl]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add
      (ih (fun i hi => h i (Finset.mem_insert_of_mem hi)))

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

/-- Alternating sum of squared binomial coefficients:
$\sum_{r=0}^{2j} (-1)^r \binom{2j}{r}^2 = (-1)^j \binom{2j}{j}$. -/
lemma sum_neg_one_pow_choose_sq (j : ℕ) :
    ∑ r ∈ Finset.range (2 * j + 1), (-1 : ℤ) ^ r * ((2 * j).choose r : ℤ) ^ 2 =
      (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) := by
  have hpoly : ((1 - X : Polynomial ℤ) ^ (2 * j)) * ((1 + X : Polynomial ℤ) ^ (2 * j)) =
      (1 - X ^ 2 : Polynomial ℤ) ^ (2 * j) := by
    rw [← mul_pow]
    congr 1
    ring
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

/-- Vandermonde helper: $\sum_{t=0}^{d} \binom{m}{d - t} \binom{d}{t} = \binom{m + d}{d}$. -/
private lemma vandermonde_sum_choose (m d : ℕ) :
    ∑ t ∈ Finset.range (d + 1), m.choose (d - t) * d.choose t = (m + d).choose d := by
  have h := Nat.add_choose_eq m d d
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => m.choose i * d.choose j)] at h
  rw [h]
  rw [← Finset.sum_range_reflect (fun t => m.choose (d - t) * d.choose t) (d + 1)]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have htd : t ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  have hsub : d + 1 - 1 - t = d - t := by omega
  have hsub2 : d - (d - t) = t := by omega
  rw [hsub, hsub2]

/-- Li Shanlan's identity in $\mathbb{N}$:
$\binom{k}{m}^2 = \sum_{r=0}^m \binom{m}{r}^2 \binom{k+r}{2m}$. -/
lemma choose_sq_eq_li_shanlan_nat (k m : ℕ) :
    k.choose m * k.choose m =
      ∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k + r).choose (2 * m) := by
  have hrhs :
      ∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k + r).choose (2 * m) =
      ∑ r ∈ Finset.range (m + 1), ∑ a ∈ Finset.range (2 * m + 1),
        m.choose r * m.choose r * (k.choose a * r.choose (2 * m - a)) := by
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Nat.add_choose_eq k r (2 * m), Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => k.choose a * r.choose b), Finset.mul_sum]
  rw [hrhs, Finset.sum_comm]
  have hsplit : 2 * m + 1 = m + (m + 1) := by omega
  rw [hsplit, Finset.sum_range_add]
  have hzero : ∑ a ∈ Finset.range m, ∑ r ∈ Finset.range (m + 1),
      m.choose r * m.choose r * (k.choose a * r.choose (2 * m - a)) = 0 := by
    apply Finset.sum_eq_zero
    intro a ha
    have ham : a < m := Finset.mem_range.mp ha
    apply Finset.sum_eq_zero
    intro r hr
    have hrm : r ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have hlt : r < 2 * m - a := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    ring
  rw [hzero, zero_add]
  have hinner : ∀ t ∈ Finset.range (m + 1),
      ∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k.choose (m + t) * r.choose (2 * m - (m + t))) =
        k.choose (m + t) * (m + t).choose m * m.choose t := by
    intro t ht
    have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
    set b := m - t
    have hb_eq : 2 * m - (m + t) = b := by omega
    rw [hb_eq]
    have hsplit2 : m + 1 = b + (t + 1) := by omega
    rw [hsplit2, Finset.sum_range_add]
    have hz2 : ∑ r ∈ Finset.range b,
        m.choose r * m.choose r * (k.choose (m + t) * r.choose b) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]
      ring
    rw [hz2, zero_add]
    have hstep : ∑ s ∈ Finset.range (t + 1),
        m.choose (b + s) * m.choose (b + s) * (k.choose (m + t) * (b + s).choose b) =
        k.choose (m + t) * m.choose b * ∑ s ∈ Finset.range (t + 1), m.choose (t - s) * t.choose s := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s hs
      have hst : s ≤ t := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      have hbsm : b + s ≤ m := by omega
      have h1 : m.choose (b + s) * (b + s).choose b = m.choose b * (m - b).choose (b + s - b) :=
        Nat.choose_mul (Nat.le_add_right b s)
      have hsub1 : m - b = t := by omega
      have hsub2 : b + s - b = s := by omega
      have hsub3 : m - (b + s) = t - s := by omega
      rw [hsub1, hsub2] at h1
      have hsym : m.choose (b + s) = m.choose (t - s) := by
        rw [← hsub3]; exact (Nat.choose_symm hbsm).symm
      calc m.choose (b + s) * m.choose (b + s) * (k.choose (m + t) * (b + s).choose b)
          = k.choose (m + t) * m.choose (b + s) * (m.choose (b + s) * (b + s).choose b) := by ring
        _ = k.choose (m + t) * m.choose (b + s) * (m.choose b * t.choose s) := by rw [h1]
        _ = k.choose (m + t) * m.choose b * (m.choose (t - s) * t.choose s) := by
              rw [hsym]; ring
    rw [hstep, vandermonde_sum_choose]
    have hsym_b : m.choose b = m.choose t := Nat.choose_symm htm
    have hsym_mt : (m + t).choose t = (m + t).choose m := by
      have h := Nat.choose_symm (Nat.le_add_left t m)
      have hsub : m + t - t = m := by omega
      rw [hsub] at h
      exact h.symm
    rw [hsym_b, hsym_mt]
    ring
  rw [Finset.sum_congr rfl hinner]
  by_cases hkm : m ≤ k
  · have hstep2 : ∑ t ∈ Finset.range (m + 1), k.choose (m + t) * (m + t).choose m * m.choose t =
        k.choose m * ∑ t ∈ Finset.range (m + 1), (k - m).choose t * m.choose (m - t) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have htm : t ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have h1 : k.choose (m + t) * (m + t).choose m = k.choose m * (k - m).choose (m + t - m) :=
        Nat.choose_mul (Nat.le_add_right m t)
      have hsub : m + t - m = t := by omega
      rw [hsub] at h1
      rw [h1, ← Nat.choose_symm htm]
      ring
    rw [hstep2]
    have hv := Nat.add_choose_eq (k - m) m m
    rw [Nat.sub_add_cancel hkm, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun a b => (k - m).choose a * m.choose b)] at hv
    rw [← hv]
  · have hlt : k < m := by omega
    rw [Nat.choose_eq_zero_of_lt hlt, zero_mul]
    symm
    apply Finset.sum_eq_zero
    intro t _
    rw [Nat.choose_eq_zero_of_lt (by omega)]
    ring

/-- The binomial polynomial $\binom{X}{m} \in \mathbb{Q}[X]$. -/
noncomputable def choosePoly (m : ℕ) : Polynomial ℚ :=
  ((m.factorial : ℚ)⁻¹) • descPochhammer ℚ m

private lemma choosePoly_eval_nat (m k : ℕ) :
    (choosePoly m).eval (k : ℚ) = (k.choose m : ℚ) := by
  simp only [choosePoly, eval_smul, smul_eq_mul, descPochhammer_eval_eq_descFactorial]
  have hfact : (m.factorial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)
  rw [Nat.choose_eq_descFactorial_div_factorial]
  have hdvd : m.factorial ∣ k.descFactorial m := Nat.factorial_dvd_descFactorial k m
  rw [Nat.cast_div hdvd hfact]
  field_simp

private lemma natDegree_choosePoly (m : ℕ) : (choosePoly m).natDegree ≤ m := by
  unfold choosePoly
  refine le_trans (natDegree_smul_le _ _) ?_
  rw [descPochhammer_natDegree]

/-- Two rational polynomials agreeing on all natural numbers are equal. -/
private lemma eq_of_eval_nat_eq {P Q : Polynomial ℚ}
    (h : ∀ k : ℕ, P.eval (k : ℚ) = Q.eval (k : ℚ)) : P = Q := by
  by_contra hne
  have hsub : P - Q ≠ 0 := sub_ne_zero.mpr hne
  have hinf : Set.Infinite (Set.range (fun k : ℕ => (k : ℚ))) :=
    Set.infinite_range_of_injective Nat.cast_injective
  have hsub_roots : Set.range (fun k : ℕ => (k : ℚ)) ⊆ ((P - Q).roots.toFinset : Set ℚ) := by
    rintro _ ⟨k, rfl⟩
    simp only [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hsub, IsRoot.def, eval_sub]
    rw [h k, sub_self]
  exact hinf (((P - Q).roots.toFinset.finite_toSet).subset hsub_roots)

private lemma choosePoly_fwdDiff (m : ℕ) :
    (choosePoly (m + 1)).comp (X + 1) - choosePoly (m + 1) = choosePoly m := by
  apply eq_of_eval_nat_eq
  intro k
  simp only [eval_sub, eval_comp, eval_add, eval_X, eval_one]
  rw [show (k : ℚ) + 1 = ((k + 1 : ℕ) : ℚ) by push_cast; ring]
  rw [choosePoly_eval_nat, choosePoly_eval_nat, choosePoly_eval_nat]
  rw [Nat.choose_succ_succ]
  push_cast
  ring

private lemma descPochhammer_symm (m : ℕ) :
    (descPochhammer ℚ m).comp (C ((m : ℚ) - 1) - X) = (-1 : ℚ) ^ m • descPochhammer ℚ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hcomp : (descPochhammer ℚ (m + 1)).comp (C (((m + 1 : ℕ) : ℚ) - 1) - X) =
        (descPochhammer ℚ m).comp (C ((m : ℚ) - 1) - (X - 1)) * (C (m : ℚ) - X - C (m : ℚ)) := by
      rw [descPochhammer_succ_right, mul_comp, sub_comp, X_comp, natCast_comp]
      have harg : C (((m + 1 : ℕ) : ℚ) - 1) - X = C ((m : ℚ) - 1) - (X - 1) := by
        push_cast; simp only [map_add, map_sub, map_one]; ring
      have harg2 : C (((m + 1 : ℕ) : ℚ) - 1) - X = C (m : ℚ) - X := by
        push_cast; ring
      rw [harg]
      congr 1
      rw [← harg, harg2, map_natCast]
    have hshift : (descPochhammer ℚ m).comp (C ((m : ℚ) - 1) - (X - 1)) =
        (-1 : ℚ) ^ m • (descPochhammer ℚ m).comp (X - 1) := by
      have h1 : C ((m : ℚ) - 1) - (X - 1) = (C ((m : ℚ) - 1) - X).comp (X - 1) := by
        simp [sub_comp]
      rw [h1, ← comp_assoc, ih, smul_comp]
    have hpoch_shift : (descPochhammer ℚ m).comp (X - 1) * X = descPochhammer ℚ (m + 1) := by
      rw [descPochhammer_succ_left, mul_comm]
    calc (descPochhammer ℚ (m + 1)).comp (C (((m + 1 : ℕ) : ℚ) - 1) - X)
        = ((-1 : ℚ) ^ m • (descPochhammer ℚ m).comp (X - 1)) * (C (m : ℚ) - X - C (m : ℚ)) := by
            rw [hcomp, hshift]
      _ = ((-1 : ℚ) ^ m • (descPochhammer ℚ m).comp (X - 1)) * (-X) := by
            congr 1; ring
      _ = (-1 : ℚ) ^ (m + 1) • ((descPochhammer ℚ m).comp (X - 1) * X) := by
            rw [pow_succ, mul_neg, smul_mul_assoc, ← neg_smul, show -((-1 : ℚ) ^ m) = (-1 : ℚ) ^ m * (-1) by ring]
      _ = (-1 : ℚ) ^ (m + 1) • descPochhammer ℚ (m + 1) := by rw [hpoch_shift]

private lemma choosePoly_symm (m : ℕ) :
    (choosePoly m).comp (C ((m : ℚ) - 1) - X) = (-1 : ℚ) ^ m • choosePoly m := by
  unfold choosePoly
  rw [smul_comp, descPochhammer_symm, smul_comm]

private lemma choosePoly_sq_eq_li_shanlan (m : ℕ) :
    (choosePoly m) ^ 2 =
      ∑ r ∈ Finset.range (m + 1),
        ((m.choose r : ℚ) ^ 2) • (choosePoly (2 * m)).comp (X + C (r : ℚ)) := by
  apply eq_of_eval_nat_eq
  intro k
  simp only [eval_pow, eval_finsetSum, eval_smul, smul_eq_mul, eval_comp, eval_add, eval_X, eval_C]
  rw [choosePoly_eval_nat]
  have hnat := choose_sq_eq_li_shanlan_nat k m
  have hcast : ((k.choose m * k.choose m : ℕ) : ℚ) =
      ((∑ r ∈ Finset.range (m + 1), m.choose r * m.choose r * (k + r).choose (2 * m) : ℕ) : ℚ) := by
    exact_mod_cast hnat
  push_cast at hcast
  rw [sq, hcast]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [show (k : ℚ) + (r : ℚ) = ((k + r : ℕ) : ℚ) by push_cast; ring, choosePoly_eval_nat]
  ring

/-- Forward difference operator $\Delta P(X) = P(X + 1) - P(X)$. -/
noncomputable def fwdDiff (P : Polynomial ℚ) : Polynomial ℚ :=
  P.comp (X + 1) - P

private lemma fwdDiff_add (P Q : Polynomial ℚ) :
    fwdDiff (P + Q) = fwdDiff P + fwdDiff Q := by
  simp only [fwdDiff, add_comp]; ring

private lemma fwdDiff_smul (c : ℚ) (P : Polynomial ℚ) :
    fwdDiff (c • P) = c • fwdDiff P := by
  simp only [fwdDiff, smul_comp, smul_sub]

private lemma fwdDiff_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℚ) :
    fwdDiff (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [fwdDiff]
  | insert a s ha ih => rw [Finset.sum_insert ha, fwdDiff_add, ih, Finset.sum_insert ha]

private lemma fwdDiff_iterate_smul (t : ℕ) (c : ℚ) (P : Polynomial ℚ) :
    fwdDiff^[t] (c • P) = c • fwdDiff^[t] P := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_smul]

private lemma fwdDiff_iterate_sum {ι : Type*} (t : ℕ) (s : Finset ι) (f : ι → Polynomial ℚ) :
    fwdDiff^[t] (∑ i ∈ s, f i) = ∑ i ∈ s, fwdDiff^[t] (f i) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_sum]

private lemma fwdDiff_comp_add_C (P : Polynomial ℚ) (c : ℚ) :
    fwdDiff (P.comp (X + C c)) = (fwdDiff P).comp (X + C c) := by
  simp only [fwdDiff, sub_comp, comp_assoc]
  congr 2
  simp [add_comp, add_assoc, add_comm]

private lemma fwdDiff_iterate_comp_add_C (t : ℕ) (P : Polynomial ℚ) (c : ℚ) :
    fwdDiff^[t] (P.comp (X + C c)) = (fwdDiff^[t] P).comp (X + C c) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', ih, fwdDiff_comp_add_C]

private lemma fwdDiff_iterate_choosePoly (n t : ℕ) (ht : t ≤ n) :
    fwdDiff^[t] (choosePoly n) = choosePoly (n - t) := by
  induction t generalizing n with
  | zero => simp
  | succ t ih =>
    have hn : 1 ≤ n := by omega
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn
    rw [Function.iterate_succ_apply]
    have hstep : fwdDiff (choosePoly (m + 1)) = choosePoly m := choosePoly_fwdDiff m
    rw [hstep, ih m (by omega)]
    congr 1; omega

private lemma coeff_comp_X_add_one_natDegree (P : Polynomial ℚ) :
    (P.comp (X + 1)).coeff P.natDegree = P.coeff P.natDegree := by
  set d := P.natDegree
  have h1 : P.comp (X + 1) = ∑ i ∈ Finset.range (d + 1), C (P.coeff i) * (X + 1) ^ i := by
    conv_lhs => rw [P.as_sum_range]
    rw [Polynomial.sum_comp]
    refine Finset.sum_congr rfl ?_
    intro i _
    rw [← C_mul_X_pow_eq_monomial, mul_comp, C_comp, pow_comp, X_comp]
  rw [h1, finsetSum_coeff, Finset.sum_range_succ]
  have hlower : ∑ i ∈ Finset.range d, (C (P.coeff i) * (X + 1) ^ i).coeff d = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hid : i < d := Finset.mem_range.mp hi
    apply coeff_eq_zero_of_natDegree_lt
    refine lt_of_le_of_lt natDegree_mul_le ?_
    rw [natDegree_C, zero_add]
    refine lt_of_le_of_lt natDegree_pow_le ?_
    have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    rw [hdeg1, mul_one]; exact hid
  rw [hlower, zero_add, coeff_C_mul]
  have hmo : (X + 1 : Polynomial ℚ).Monic := monic_X_add_C 1
  have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
  have hdd : ((X + 1 : Polynomial ℚ) ^ d).natDegree = d := by
    rw [hmo.natDegree_pow, hdeg1, mul_one]
  have hmon : ((X + 1 : Polynomial ℚ) ^ d).coeff d = 1 := by
    have hlc := (hmo.pow d).leadingCoeff
    rwa [leadingCoeff, hdd] at hlc
  rw [hmon, mul_one]

private lemma natDegree_fwdDiff_lt {P : Polynomial ℚ} (hP : 0 < P.natDegree) :
    (fwdDiff P).natDegree < P.natDegree := by
  set d := P.natDegree
  have hle : (fwdDiff P).natDegree ≤ d := by
    refine le_trans (natDegree_sub_le _ _) (max_le ?_ le_rfl)
    rw [natDegree_comp]
    have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    rw [hdeg1, mul_one]
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hne : fwdDiff P ≠ 0 := by
    intro h0; rw [h0, natDegree_zero] at heq; omega
  have hlc : (fwdDiff P).coeff d ≠ 0 := by
    rw [← heq]; exact leadingCoeff_ne_zero.mpr hne
  apply hlc
  unfold fwdDiff
  rw [coeff_sub, coeff_comp_X_add_one_natDegree, sub_self]

private lemma fwdDiff_of_natDegree_eq_zero {P : Polynomial ℚ} (hP : P.natDegree = 0) :
    fwdDiff P = 0 := by
  rw [eq_C_of_natDegree_eq_zero hP]
  simp [fwdDiff]

private lemma fwdDiff_iterate_eq_zero {P : Polynomial ℚ} {d : ℕ} (hP : P.natDegree ≤ d) :
    fwdDiff^[d + 1] P = 0 := by
  induction d generalizing P with
  | zero =>
    have h0 : P.natDegree = 0 := Nat.eq_zero_of_le_zero hP
    simp [fwdDiff_of_natDegree_eq_zero h0]
  | succ d ih =>
    rw [Function.iterate_succ_apply]
    by_cases h0 : P.natDegree = 0
    · rw [fwdDiff_of_natDegree_eq_zero h0]
      clear ih h0 hP P
      induction d + 1 with
      | zero => rfl
      | succ k ihk => rw [Function.iterate_succ_apply', ihk]; simp [fwdDiff]
    · have hpos : 0 < P.natDegree := Nat.pos_of_ne_zero h0
      have hlt : (fwdDiff P).natDegree < P.natDegree := natDegree_fwdDiff_lt hpos
      exact ih (by omega)

/-- Alternating polynomial antiderivative solving $G(X+1) + G(X) = P(X+1)$, i.e.
$G(X) + G(X-1) = P(X)$, for $\deg P \le d$. -/
noncomputable def altAntiDiff (d : ℕ) (P : Polynomial ℚ) : Polynomial ℚ :=
  ∑ t ∈ Finset.range (d + 1),
    ((1 / 2 : ℚ) * (-1 / 2 : ℚ) ^ t) • fwdDiff^[t] (P.comp (X + 1))

private lemma altAntiDiff_spec {P : Polynomial ℚ} {d : ℕ} (hP : P.natDegree ≤ d) :
    (altAntiDiff d P).comp (X + 1) + altAntiDiff d P = P.comp (X + 1) := by
  have hQ : (P.comp (X + 1)).natDegree ≤ d := by
    rw [natDegree_comp]
    have hdeg1 : (X + 1 : Polynomial ℚ).natDegree = 1 := by compute_degree!
    rw [hdeg1, mul_one]; exact hP
  have hrew : (altAntiDiff d P).comp (X + 1) + altAntiDiff d P =
      (2 : ℚ) • altAntiDiff d P + fwdDiff (altAntiDiff d P) := by
    unfold fwdDiff
    rw [two_smul]
    abel
  rw [hrew]
  unfold altAntiDiff
  rw [Finset.smul_sum, fwdDiff_sum]
  have h1 : ∑ t ∈ Finset.range (d + 1),
      (2 : ℚ) • (((1 / 2 : ℚ) * (-1 / 2 : ℚ) ^ t) • fwdDiff^[t] (P.comp (X + 1))) =
      ∑ t ∈ Finset.range (d + 1), (-1 / 2 : ℚ) ^ t • fwdDiff^[t] (P.comp (X + 1)) := by
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [smul_smul]; congr 1; ring
  have h2 : ∑ t ∈ Finset.range (d + 1),
      fwdDiff (((1 / 2 : ℚ) * (-1 / 2 : ℚ) ^ t) • fwdDiff^[t] (P.comp (X + 1))) =
      - ∑ t ∈ Finset.range (d + 1),
          (-1 / 2 : ℚ) ^ (t + 1) • fwdDiff^[t + 1] (P.comp (X + 1)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro t _
    rw [fwdDiff_smul, ← Function.iterate_succ_apply' fwdDiff t (P.comp (X + 1)), ← neg_smul]
    congr 1; ring
  rw [h1, h2, ← sub_eq_add_neg]
  have htele :
      (∑ t ∈ Finset.range (d + 1), (-1 / 2 : ℚ) ^ t • fwdDiff^[t] (P.comp (X + 1))) -
      (∑ t ∈ Finset.range (d + 1), (-1 / 2 : ℚ) ^ (t + 1) • fwdDiff^[t + 1] (P.comp (X + 1))) =
      (-1 / 2 : ℚ) ^ 0 • fwdDiff^[0] (P.comp (X + 1)) -
      (-1 / 2 : ℚ) ^ (d + 1) • fwdDiff^[d + 1] (P.comp (X + 1)) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ]
    abel
  rw [htele, fwdDiff_iterate_eq_zero hQ]
  simp

private lemma altAntiDiff_add_comp_sub_one {P : Polynomial ℚ} {d : ℕ} (hP : P.natDegree ≤ d) :
    altAntiDiff d P + (altAntiDiff d P).comp (X - 1) = P := by
  have h := congrArg (fun R : Polynomial ℚ => R.comp (X - 1)) (altAntiDiff_spec hP)
  rw [add_comp, comp_assoc, comp_assoc] at h
  have hcancel : (X + 1 : Polynomial ℚ).comp (X - 1) = X := by
    simp [add_comp]
  rw [hcancel, comp_X, comp_X] at h
  exact h

private lemma eq_zero_of_comp_add_one_add_eq_zero {H : Polynomial ℚ}
    (hH : H.comp (X + 1) + H = 0) : H = 0 := by
  by_contra hne
  have hlc : H.coeff H.natDegree ≠ 0 := leadingCoeff_ne_zero.mpr hne
  have hcoeff := congrArg (fun R : Polynomial ℚ => R.coeff H.natDegree) hH
  rw [coeff_add, coeff_zero, coeff_comp_X_add_one_natDegree] at hcoeff
  apply hlc
  linarith

/-- For even $m = 2j$, the telescoping polynomial $G_{2j}$ solving $G(X) + G(X-1) = \binom{X}{2j}^2$. -/
noncomputable def telePoly (j : ℕ) : Polynomial ℚ :=
  altAntiDiff (4 * j) ((choosePoly (2 * j)) ^ 2)

private lemma natDegree_choosePoly_sq (m : ℕ) : ((choosePoly m) ^ 2).natDegree ≤ 2 * m := by
  refine le_trans natDegree_pow_le ?_
  have h := natDegree_choosePoly m
  omega

private lemma telePoly_spec (j : ℕ) :
    telePoly j + (telePoly j).comp (X - 1) = (choosePoly (2 * j)) ^ 2 := by
  have hdeg : ((choosePoly (2 * j)) ^ 2).natDegree ≤ 4 * j := by
    have h := natDegree_choosePoly_sq (2 * j); omega
  exact altAntiDiff_add_comp_sub_one hdeg

private lemma telePoly_symm (j : ℕ) :
    (telePoly j).comp (C ((2 * j : ℚ) - 2) - X) = telePoly j := by
  set G := telePoly j
  set H := G.comp (C ((2 * j : ℚ) - 2) - X) - G
  suffices h0 : H = 0 by exact sub_eq_zero.mp h0
  apply eq_zero_of_comp_add_one_add_eq_zero
  have hsym_f : ((choosePoly (2 * j)) ^ 2).comp (C ((2 * j : ℚ) - 1) - X) =
      (choosePoly (2 * j)) ^ 2 := by
    rw [pow_comp]
    have hs := choosePoly_symm (2 * j)
    push_cast at hs
    rw [hs, smul_pow]
    have hpow : ((-1 : ℚ) ^ (2 * j)) ^ 2 = 1 := by
      rw [← pow_mul]; norm_num
    rw [hpow, one_smul]
  have h1 : G.comp (C ((2 * j : ℚ) - 2) - (X + 1)) + G.comp (C ((2 * j : ℚ) - 2) - X) =
      ((choosePoly (2 * j)) ^ 2).comp (C ((2 * j : ℚ) - 2) - X) := by
    have h := congrArg (fun R : Polynomial ℚ => R.comp (C ((2 * j : ℚ) - 2) - X)) (telePoly_spec j)
    rw [add_comp, comp_assoc] at h
    have harg : (X - 1 : Polynomial ℚ).comp (C ((2 * j : ℚ) - 2) - X) =
        C ((2 * j : ℚ) - 2) - (X + 1) := by
      simp [sub_comp]; ring
    rw [harg, add_comm] at h
    exact h
  have h2 : G.comp (X + 1) + G = ((choosePoly (2 * j)) ^ 2).comp (X + 1) := by
    have hdeg : ((choosePoly (2 * j)) ^ 2).natDegree ≤ 4 * j := by
      have h := natDegree_choosePoly_sq (2 * j); omega
    exact altAntiDiff_spec hdeg
  have h3 : ((choosePoly (2 * j)) ^ 2).comp (C ((2 * j : ℚ) - 2) - X) =
      ((choosePoly (2 * j)) ^ 2).comp (X + 1) := by
    have harg : C ((2 * j : ℚ) - 2) - X = (C ((2 * j : ℚ) - 1) - X).comp (X + 1) := by
      simp only [sub_comp, C_comp, X_comp, one_comp, map_sub, map_one, map_ofNat]
      ring
    rw [harg, ← comp_assoc, hsym_f]
  have hHcomp : H.comp (X + 1) + H =
      (G.comp (C ((2 * j : ℚ) - 2) - (X + 1)) + G.comp (C ((2 * j : ℚ) - 2) - X)) -
      (G.comp (X + 1) + G) := by
    simp only [H, sub_comp, comp_assoc, C_comp, X_comp]
    ring
  rw [hHcomp, h1, h2, h3, sub_self]

private lemma telePoly_deriv_neg_one (j : ℕ) :
    (Polynomial.derivative (telePoly j)).eval (-1 : ℚ) = 0 := by
  set G := telePoly j
  have hspec := congrArg Polynomial.derivative (telePoly_spec j)
  rw [derivative_add, derivative_comp, derivative_sub, derivative_X, derivative_one, sub_zero,
    one_mul, derivative_pow] at hspec
  have hstep : ∀ k < 2 * j,
      (derivative G).eval (k : ℚ) + (derivative G).eval ((k : ℚ) - 1) = 0 := by
    intro k hk
    have he := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) hspec
    simp only [eval_add, eval_comp, eval_sub, eval_X, eval_one, eval_mul, eval_pow] at he
    rw [choosePoly_eval_nat, Nat.choose_eq_zero_of_lt hk] at he
    simpa using he
  have hind : ∀ n ≤ 2 * j,
      (derivative G).eval ((n : ℚ) - 1) = (-1 : ℚ) ^ n * (derivative G).eval (-1 : ℚ) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hle
      have hn : n < 2 * j := by omega
      have h1 := hstep n hn
      have h2 := ih (by omega)
      have hcast : (((n + 1 : ℕ) : ℚ) - 1) = (n : ℚ) := by push_cast; ring
      rw [hcast, pow_succ]
      linarith
  have hval1 : (derivative G).eval ((2 * j : ℚ) - 1) = (derivative G).eval (-1 : ℚ) := by
    have h := hind (2 * j) le_rfl
    push_cast at h
    have hpow : (-1 : ℚ) ^ (2 * j) = 1 := by rw [pow_mul]; norm_num
    rw [hpow, one_mul] at h
    exact h
  have hsym := congrArg Polynomial.derivative (telePoly_symm j)
  rw [derivative_comp, derivative_sub, derivative_C, derivative_X, zero_sub] at hsym
  have hval2 := congrArg (fun R : Polynomial ℚ => R.eval (-1 : ℚ)) hsym
  simp only [eval_mul, eval_neg, eval_one, eval_comp, eval_sub, eval_C, eval_X] at hval2
  have harg : (2 * (j : ℚ) - 2) - (-1 : ℚ) = 2 * (j : ℚ) - 1 := by ring
  rw [harg] at hval2
  linarith

private lemma two_mul_telePoly_eval_neg_one (j : ℕ) :
    2 * (telePoly j).eval (-1 : ℚ) = (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) / (16 : ℚ) ^ j := by
  unfold telePoly altAntiDiff
  simp only [eval_finsetSum, eval_smul, smul_eq_mul, Finset.mul_sum]
  have h1 : ∑ t ∈ Finset.range (4 * j + 1),
      2 * (1 / 2 * (-1 / 2 : ℚ) ^ t * (fwdDiff^[t] (((choosePoly (2 * j)) ^ 2).comp (X + 1))).eval (-1)) =
      ∑ t ∈ Finset.range (4 * j + 1),
        (-1 / 2 : ℚ) ^ t * (fwdDiff^[t] ((choosePoly (2 * j)) ^ 2)).eval 0 := by
    refine Finset.sum_congr rfl ?_
    intro t _
    have hc : ((choosePoly (2 * j)) ^ 2).comp (X + 1) =
        ((choosePoly (2 * j)) ^ 2).comp (X + C (1 : ℚ)) := by simp
    rw [hc, fwdDiff_iterate_comp_add_C, eval_comp]
    simp only [eval_add, eval_X, eval_C]
    ring
  rw [h1, choosePoly_sq_eq_li_shanlan (2 * j)]
  have h2 : ∑ t ∈ Finset.range (4 * j + 1),
      (-1 / 2 : ℚ) ^ t *
        (fwdDiff^[t] (∑ r ∈ Finset.range (2 * j + 1),
          ((2 * j).choose r : ℚ) ^ 2 • (choosePoly (2 * (2 * j))).comp (X + C (r : ℚ)))).eval 0 =
      ∑ r ∈ Finset.range (2 * j + 1), ((2 * j).choose r : ℚ) ^ 2 *
        ∑ t ∈ Finset.range (4 * j + 1),
          (-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ) := by
    have hexp : ∀ t ∈ Finset.range (4 * j + 1),
        (-1 / 2 : ℚ) ^ t *
          (fwdDiff^[t] (∑ r ∈ Finset.range (2 * j + 1),
            ((2 * j).choose r : ℚ) ^ 2 • (choosePoly (2 * (2 * j))).comp (X + C (r : ℚ)))).eval 0 =
        ∑ r ∈ Finset.range (2 * j + 1), ((2 * j).choose r : ℚ) ^ 2 *
          ((-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ)) := by
      intro t ht
      have htle : t ≤ 4 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      rw [fwdDiff_iterate_sum, eval_finsetSum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [fwdDiff_iterate_smul, fwdDiff_iterate_comp_add_C,
        show 2 * (2 * j) = 4 * j by omega,
        fwdDiff_iterate_choosePoly (4 * j) t htle,
        eval_smul, smul_eq_mul, eval_comp, eval_add, eval_X, eval_C, zero_add,
        choosePoly_eval_nat]
      ring
    rw [Finset.sum_congr rfl hexp, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [Finset.mul_sum]
  rw [h2]
  have hinner : ∀ r ∈ Finset.range (2 * j + 1),
      ∑ t ∈ Finset.range (4 * j + 1), (-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ) =
        (-1 : ℚ) ^ r / (16 : ℚ) ^ j := by
    intro r hr
    have hrle : r ≤ 2 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    have href : ∑ t ∈ Finset.range (4 * j + 1), (-1 / 2 : ℚ) ^ t * (r.choose (4 * j - t) : ℚ) =
        ∑ u ∈ Finset.range (4 * j + 1), (-1 / 2 : ℚ) ^ (4 * j - u) * (r.choose u : ℚ) := by
      rw [← Finset.sum_range_reflect (fun u => (-1 / 2 : ℚ) ^ (4 * j - u) * (r.choose u : ℚ)) (4 * j + 1)]
      refine Finset.sum_congr rfl ?_
      intro t ht
      have htle : t ≤ 4 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
      have hs1 : 4 * j + 1 - 1 - t = 4 * j - t := by omega
      have hs2 : 4 * j - (4 * j - t) = t := by omega
      rw [hs1, hs2]
    rw [href]
    have hsplit : 4 * j + 1 = (r + 1) + (4 * j - r) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hz : ∑ u ∈ Finset.range (4 * j - r),
        (-1 / 2 : ℚ) ^ (4 * j - (r + 1 + u)) * (r.choose (r + 1 + u) : ℚ) = 0 := by
      apply Finset.sum_eq_zero
      intro u _
      rw [Nat.choose_eq_zero_of_lt (by omega)]
      simp
    rw [hz, add_zero]
    have hpow16 : (16 : ℚ) ^ j = (2 : ℚ) ^ (4 * j) := by
      rw [show (16 : ℚ) = (2 : ℚ) ^ 4 by norm_num, ← pow_mul]
    have hpow_term : ∀ u ∈ Finset.range (r + 1),
        (-1 / 2 : ℚ) ^ (4 * j - u) * (r.choose u : ℚ) =
          (1 / (16 : ℚ) ^ j) * ((-2 : ℚ) ^ u * (1 : ℚ) ^ (r - u) * (r.choose u : ℚ)) := by
      intro u hu
      have hur : u ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp hu)
      have hu4j : u ≤ 4 * j := by omega
      have hne : (-1 / 2 : ℚ) ^ u ≠ 0 := pow_ne_zero u (by norm_num)
      have h4j_even : (-1 / 2 : ℚ) ^ (4 * j) = 1 / (16 : ℚ) ^ j := by
        rw [hpow16, div_pow]
        have hneg : (-1 : ℚ) ^ (4 * j) = 1 := by rw [pow_mul]; norm_num
        rw [hneg]
      have hdiv : (-1 / 2 : ℚ) ^ (4 * j - u) = (-1 / 2 : ℚ) ^ (4 * j) / (-1 / 2 : ℚ) ^ u := by
        rw [eq_div_iff hne, ← pow_add, Nat.sub_add_cancel hu4j]
      rw [hdiv, h4j_even, one_pow, mul_one]
      have hinv : (1 : ℚ) / (-1 / 2 : ℚ) ^ u = (-2 : ℚ) ^ u := by
        rw [one_div, ← inv_pow]; congr 1; norm_num
      calc (1 / (16 : ℚ) ^ j) / (-1 / 2 : ℚ) ^ u * (r.choose u : ℚ)
          = (1 / (16 : ℚ) ^ j) * ((1 / (-1 / 2 : ℚ) ^ u) * (r.choose u : ℚ)) := by ring
        _ = (1 / (16 : ℚ) ^ j) * ((-2 : ℚ) ^ u * (r.choose u : ℚ)) := by rw [hinv]
    rw [Finset.sum_congr rfl hpow_term, ← Finset.mul_sum, ← add_pow]
    have hneg2 : (-2 + 1 : ℚ) = -1 := by norm_num
    rw [hneg2]
    ring
  rw [Finset.sum_congr rfl (fun r hr => by rw [hinner r hr])]
  have hsum_int := sum_neg_one_pow_choose_sq j
  have hsum_rat : (∑ r ∈ Finset.range (2 * j + 1), (-1 : ℚ) ^ r * ((2 * j).choose r : ℚ) ^ 2) =
      (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) := by
    exact_mod_cast hsum_int
  calc ∑ r ∈ Finset.range (2 * j + 1), ((2 * j).choose r : ℚ) ^ 2 * ((-1 : ℚ) ^ r / (16 : ℚ) ^ j)
      = (∑ r ∈ Finset.range (2 * j + 1), (-1 : ℚ) ^ r * ((2 * j).choose r : ℚ) ^ 2) / (16 : ℚ) ^ j := by
          rw [Finset.sum_div]
          refine Finset.sum_congr rfl ?_
          intro r _; ring
    _ = (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) / (16 : ℚ) ^ j := by rw [hsum_rat]

/-- Integer forward difference operator on $\mathbb{Z}[X]$. -/
noncomputable def fwdDiffInt (P : Polynomial ℤ) : Polynomial ℤ :=
  P.comp (X + 1) - P

private lemma map_fwdDiffInt (P : Polynomial ℤ) :
    (fwdDiffInt P).map (Int.castRingHom ℚ) = fwdDiff (P.map (Int.castRingHom ℚ)) := by
  simp only [fwdDiffInt, fwdDiff, Polynomial.map_sub, map_comp, Polynomial.map_add,
    Polynomial.map_X, Polynomial.map_one]

private lemma map_fwdDiffInt_iterate (t : ℕ) (P : Polynomial ℤ) :
    (fwdDiffInt^[t] P).map (Int.castRingHom ℚ) = fwdDiff^[t] (P.map (Int.castRingHom ℚ)) := by
  induction t with
  | zero => rfl
  | succ t ih => simp only [Function.iterate_succ_apply', map_fwdDiffInt, ih]

/-- Cleared-denominator integer telescoping polynomial $H_j \in \mathbb{Z}[X]$ whose image in
$\mathbb{Q}[X]$ equals $2^{4j+1} ((2j)!)^2 \cdot \mathrm{telePoly}(j)$. -/
noncomputable def telePolyInt (j : ℕ) : Polynomial ℤ :=
  ∑ t ∈ Finset.range (4 * j + 1),
    C ((-1 : ℤ) ^ t * (2 : ℤ) ^ (4 * j - t)) *
      fwdDiffInt^[t] (((descPochhammer ℤ (2 * j)) ^ 2).comp (X + 1))

private lemma map_descPochhammer_int (m : ℕ) :
    (descPochhammer ℤ m).map (Int.castRingHom ℚ) = descPochhammer ℚ m := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [descPochhammer_succ_right, descPochhammer_succ_right, Polynomial.map_mul, ih,
      Polynomial.map_sub, Polynomial.map_X, Polynomial.map_natCast]

private lemma map_telePolyInt (j : ℕ) :
    (telePolyInt j).map (Int.castRingHom ℚ) =
      (((2 : ℕ) ^ (4 * j + 1) * ((2 * j).factorial) ^ 2 : ℕ) : ℚ) • telePoly j := by
  unfold telePolyInt telePoly altAntiDiff choosePoly
  rw [Polynomial.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  have htle : t ≤ 4 * j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
  rw [Polynomial.map_mul, map_C, map_fwdDiffInt_iterate, map_comp, Polynomial.map_pow,
    map_descPochhammer_int, Polynomial.map_add, Polynomial.map_X, Polynomial.map_one]
  rw [smul_pow, smul_comp, fwdDiff_iterate_smul, smul_smul, smul_smul, C_mul']
  congr 1
  simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    Int.cast_ofNat, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  have hfact : (((2 * j).factorial : ℚ) ^ 2) ≠ 0 :=
    pow_ne_zero 2 (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _))
  have hpow2 : (2 : ℚ) ^ (4 * j + 1) = (2 : ℚ) * (2 : ℚ) ^ (4 * j - t) * (2 : ℚ) ^ t := by
    rw [mul_assoc, ← pow_add, Nat.sub_add_cancel htle, pow_succ, mul_comm]
  rw [hpow2]
  have hneg : (-1 / 2 : ℚ) ^ t = (-1 : ℚ) ^ t / (2 : ℚ) ^ t := by
    rw [div_pow]
  rw [hneg, inv_pow]
  field_simp

/-- First-order Taylor congruence modulo $p^2$ for any integer polynomial. -/
private lemma poly_eval_add_modEq_sq (P : Polynomial ℤ) (a p : ℤ) :
    P.eval (a + p) ≡ P.eval a + p * (Polynomial.derivative P).eval a [ZMOD p ^ 2] := by
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [eval_add, derivative_add]
    have h := ihP.add ihQ
    simpa [mul_add, add_assoc, add_left_comm, add_comm] using h
  | monomial n c =>
    simp only [eval_monomial, derivative_monomial]
    cases n with
    | zero =>
      simp only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_mul, add_zero]
      exact Int.ModEq.refl _
    | succ n =>
      rw [add_comm a p, add_pow]
      rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have htail : ∑ x ∈ Finset.range n,
          p ^ (x + 1 + 1) * a ^ (n + 1 - (x + 1 + 1)) * ↑((n + 1).choose (x + 1 + 1)) ≡
          0 [ZMOD p ^ 2] := by
        rw [Int.modEq_zero_iff_dvd]
        refine Finset.dvd_sum ?_
        intro x _
        have hdvd : p ^ 2 ∣ p ^ (x + 1 + 1) := by
          rw [show x + 1 + 1 = 2 + x by omega, pow_add]
          exact dvd_mul_right _ _
        exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _
      have hsum := htail.add_right (p ^ 1 * a ^ (n + 1 - 1) * ↑((n + 1).choose 1))
      have hsum2 := hsum.add_right (p ^ 0 * a ^ (n + 1 - 0) * ↑((n + 1).choose 0))
      have hmul := hsum2.mul_left c
      refine hmul.trans ?_
      have hchoose1 : ((n + 1).choose 1 : ℤ) = (n : ℤ) + 1 := by
        rw [Nat.choose_one_right]; push_cast; ring
      simp only [zero_add, pow_one, Nat.add_sub_cancel, hchoose1, pow_zero, Nat.sub_zero,
        Nat.choose_zero_right, Nat.cast_one, mul_one, one_mul]
      have heq : c * (p * a ^ n * ((n : ℤ) + 1) + a ^ (n + 1)) =
          c * a ^ (n + 1) + p * (c * ↑(n + 1) * a ^ n) := by push_cast; ring
      rw [heq]

/-- For any odd prime $p = 2h + 1$ and $0 \le j \le h$,
$(-16)^j \binom{2j}{j}^2 \sum_{k=0}^{p-1} (-1)^k \binom{k}{2j}^2 \equiv \binom{2j}{j}^3 \pmod{p^2}$. -/
private lemma sum_alt_choose_sq_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ)
    (hj : j ≤ p / 2) :
    (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) ≡
      ((2 * j).choose j : ℤ) ^ 3 [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have h2j_lt : 2 * j < p := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    omega
  set D : ℕ := 2 ^ (4 * j + 1) * ((2 * j).factorial) ^ 2
  have hD_coprime : Nat.Coprime D (p ^ 2) := by
    refine Nat.Coprime.pow_right 2 ?_
    refine Nat.Coprime.mul_left ?_ ?_
    · exact (hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm.pow_left _
    · refine Nat.Coprime.pow_left 2 ?_
      exact (hp.coprime_iff_not_dvd.mpr (prime_not_dvd_factorial_of_lt hp h2j_lt)).symm
  set H := telePolyInt j
  have hmap := map_telePolyInt j
  have hH_rec : ∀ k : ℕ, H.eval (k : ℤ) + H.eval ((k : ℤ) - 1) =
      (D : ℤ) * (k.choose (2 * j) : ℤ) ^ 2 := by
    intro k
    have hq : ((H.eval (k : ℤ) + H.eval ((k : ℤ) - 1) : ℤ) : ℚ) =
        (((D : ℤ) * (k.choose (2 * j) : ℤ) ^ 2 : ℤ) : ℚ) := by
      push_cast
      have he1 : ((H.eval (k : ℤ) : ℤ) : ℚ) = (D : ℚ) * (telePoly j).eval (k : ℚ) := by
        rw [← eval_map_intCast H (k : ℤ)]
        have := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) hmap
        simpa [eval_smul, smul_eq_mul, D] using this
      have he2 : ((H.eval ((k : ℤ) - 1) : ℤ) : ℚ) = (D : ℚ) * (telePoly j).eval ((k : ℚ) - 1) := by
        rw [← eval_map_intCast H ((k : ℤ) - 1)]
        have := congrArg (fun R : Polynomial ℚ => R.eval ((k : ℚ) - 1)) hmap
        simpa [eval_smul, smul_eq_mul, D] using this
      rw [he1, he2, ← mul_add]
      have hsp := congrArg (fun R : Polynomial ℚ => R.eval (k : ℚ)) (telePoly_spec j)
      simp only [eval_add, eval_comp, eval_sub, eval_X, eval_one, eval_pow] at hsp
      rw [hsp, choosePoly_eval_nat]
    exact Int.cast_injective hq
  have hH_deriv : (Polynomial.derivative H).eval (-1 : ℤ) = 0 := by
    have hq : (((Polynomial.derivative H).eval (-1 : ℤ) : ℤ) : ℚ) = 0 := by
      rw [← eval_map_intCast (Polynomial.derivative H) (-1 : ℤ)]
      have hd := congrArg Polynomial.derivative hmap
      rw [derivative_map, derivative_smul] at hd
      have he := congrArg (fun R : Polynomial ℚ => R.eval (-1 : ℚ)) hd
      simpa [eval_smul, smul_eq_mul, telePoly_deriv_neg_one] using he
    exact Int.cast_injective hq
  have hH_val : 2 * H.eval (-1 : ℤ) * (16 : ℤ) ^ j =
      (D : ℤ) * (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) := by
    have hq : ((2 * H.eval (-1 : ℤ) * (16 : ℤ) ^ j : ℤ) : ℚ) =
        (((D : ℤ) * (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) : ℤ) : ℚ) := by
      push_cast
      have he1 : ((H.eval (-1 : ℤ) : ℤ) : ℚ) = (D : ℚ) * (telePoly j).eval (-1 : ℚ) := by
        rw [← eval_map_intCast H (-1 : ℤ)]
        have := congrArg (fun R : Polynomial ℚ => R.eval (-1 : ℚ)) hmap
        simpa [eval_smul, smul_eq_mul, D] using this
      rw [he1]
      have htwo := two_mul_telePoly_eval_neg_one j
      have h16 : (16 : ℚ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
      calc 2 * ((D : ℚ) * (telePoly j).eval (-1)) * (16 : ℚ) ^ j
          = (D : ℚ) * (2 * (telePoly j).eval (-1)) * (16 : ℚ) ^ j := by ring
        _ = (D : ℚ) * ((-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) / (16 : ℚ) ^ j) * (16 : ℚ) ^ j := by
              rw [htwo]
        _ = (D : ℚ) * (-1 : ℚ) ^ j * ((2 * j).choose j : ℚ) := by field_simp
    exact Int.cast_injective hq
  -- Telescoping sum: D * ∑_{k=0}^{n-1} (-1)^k C(k, 2j)^2 = H(-1) - (-1)^n * H(n - 1)
  have htele : ∀ n : ℕ,
      (D : ℤ) * (∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) =
        H.eval (-1 : ℤ) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ, mul_add, ih]
      have hr := hH_rec n
      have hcast : (((n + 1 : ℕ) : ℤ) - 1) = (n : ℤ) := by push_cast; ring
      rw [hcast]
      calc H.eval (-1) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) +
            (D : ℤ) * ((-1 : ℤ) ^ n * (n.choose (2 * j) : ℤ) ^ 2)
          = H.eval (-1) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) +
            (-1 : ℤ) ^ n * ((D : ℤ) * (n.choose (2 * j) : ℤ) ^ 2) := by ring
        _ = H.eval (-1) - (-1 : ℤ) ^ n * H.eval ((n : ℤ) - 1) +
            (-1 : ℤ) ^ n * (H.eval (n : ℤ) + H.eval ((n : ℤ) - 1)) := by rw [hr]
        _ = H.eval (-1) - (-1 : ℤ) ^ (n + 1) * H.eval (n : ℤ) := by rw [pow_succ]; ring
  have hp_odd : Odd p := hp.odd_of_ne_two hp2
  have hneg_p : (-1 : ℤ) ^ p = -1 := hp_odd.neg_one_pow
  have htele_p : (D : ℤ) * (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) =
      H.eval ((p : ℤ) - 1) + H.eval (-1 : ℤ) := by
    rw [htele p, hneg_p]; ring
  have htaylor : H.eval ((p : ℤ) - 1) ≡ H.eval (-1 : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    have h := poly_eval_add_modEq_sq H (-1 : ℤ) (p : ℤ)
    rw [hH_deriv, mul_zero, add_zero, show (-1 : ℤ) + (p : ℤ) = (p : ℤ) - 1 by ring] at h
    exact h
  have hstep1 : (D : ℤ) * (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) ≡
      2 * H.eval (-1 : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [htele_p]
    have h := htaylor.add_right (H.eval (-1 : ℤ))
    simpa [two_mul] using h
  have hstep2 : (D : ℤ) * ((16 : ℤ) ^ j *
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) ≡
      (D : ℤ) * ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ)) [ZMOD (p : ℤ) ^ 2] := by
    have h := hstep1.mul_right ((16 : ℤ) ^ j)
    rw [hH_val] at h
    simpa [mul_assoc, mul_left_comm, mul_comm] using h
  have hD_isCoprime : IsCoprime (D : ℤ) ((p : ℤ) ^ 2) := by
    exact_mod_cast hD_coprime.isCoprime
  have hstep3 : (16 : ℤ) ^ j *
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2 ≡
      (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) [ZMOD (p : ℤ) ^ 2] :=
    modEq_cancel_left_of_coprime hD_isCoprime hstep2
  have hstep4 := hstep3.mul_left ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2)
  have hl : (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ((16 : ℤ) ^ j * ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2) =
      (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2 := by
    rw [show (-16 : ℤ) = (-1 : ℤ) * 16 by norm_num, mul_pow]
    ring
  have hr : (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ)) = ((2 * j).choose j : ℤ) ^ 3 := by
    have hsq : (-1 : ℤ) ^ j * (-1 : ℤ) ^ j = 1 := by
      rw [← mul_pow]; norm_num
    calc (-1 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 * ((-1 : ℤ) ^ j * ((2 * j).choose j : ℤ))
        = ((-1 : ℤ) ^ j * (-1 : ℤ) ^ j) * ((2 * j).choose j : ℤ) ^ 3 := by ring
      _ = ((2 * j).choose j : ℤ) ^ 3 := by rw [hsq, one_mul]
  rw [hl, hr] at hstep4
  exact hstep4

/-- Binomial rearrangement $\binom{k}{j} \binom{k - j}{j} = \binom{k}{2j} \binom{2j}{j}$. -/
private lemma choose_mul_choose_sub_eq (k j : ℕ) :
    k.choose j * (k - j).choose j = k.choose (2 * j) * (2 * j).choose j := by
  have h1 : k.choose (2 * j) * (2 * j).choose j = k.choose j * (k - j).choose (2 * j - j) :=
    Nat.choose_mul (show j ≤ 2 * j by omega)
  have h2 : 2 * j - j = j := by omega
  rw [h2] at h1
  exact h1.symm

/-- **Theorem A (Reduction to $\sum \binom{2j}{j}^3$):** For any odd prime $p = 2h + 1$,
$$
  \sum_{k=0}^{p-1} (-1)^k \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j
  \equiv \sum_{j=0}^{h} \binom{2j}{j}^3 \pmod{p^2}.
$$ -/
theorem sum_alt_a_modEq_sum_central_cube (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) ≡
      ∑ j ∈ Finset.range (p / 2 + 1), ((2 * j).choose j : ℤ) ^ 3 [ZMOD (p : ℤ) ^ 2] := by
  have hlhs :
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j =
      ∑ j ∈ Finset.range (p / 2 + 1), (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
        ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2 := by
    have hinner : ∀ k ∈ Finset.range p,
        (-1 : ℤ) ^ k *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j =
        ∑ j ∈ Finset.range (p / 2 + 1),
          (-1 : ℤ) ^ k * ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
      intro k hk
      have hkp : k < p := Finset.mem_range.mp hk
      rw [Finset.mul_sum]
      have hrewrite : ∀ j : ℕ,
          (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
            (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
        intro j
        have hnat : ((k.choose j * (k - j).choose j : ℕ) : ℤ) =
            ((k.choose (2 * j) * (2 * j).choose j : ℕ) : ℤ) := by
          exact_mod_cast choose_mul_choose_sub_eq k j
        push_cast at hnat
        calc (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2
            = ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 := by ring
          _ = ((k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hnat]
          _ = (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by ring
      have h1 : ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ k * ((k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
          ∑ j ∈ Finset.range (k + 1),
            (-1 : ℤ) ^ k * ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
        refine Finset.sum_congr rfl ?_
        intro j _; rw [hrewrite j]
      rw [h1]
      set f : ℕ → ℤ := fun j =>
        (-1 : ℤ) ^ k * ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j)
      have hf_zero : ∀ j, k / 2 < j → f j = 0 := by
        intro j hj
        simp only [f, Nat.choose_eq_zero_of_lt (show k < 2 * j by omega), Nat.cast_zero]
        ring
      have hsub1 : Finset.range (k / 2 + 1) ⊆ Finset.range (k + 1) :=
        Finset.range_mono (by omega)
      have hsub2 : Finset.range (k / 2 + 1) ⊆ Finset.range (p / 2 + 1) :=
        Finset.range_mono (by omega)
      have eq1 : ∑ j ∈ Finset.range (k + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
        (Finset.sum_subset hsub1 (fun j _ hj => hf_zero j (by
          simp only [Finset.mem_range] at hj; omega))).symm
      have eq2 : ∑ j ∈ Finset.range (p / 2 + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
        (Finset.sum_subset hsub2 (fun j _ hj => hf_zero j (by
          simp only [Finset.mem_range] at hj; omega))).symm
      exact eq1.trans eq2.symm
    rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
    refine Finset.sum_congr rfl ?_
    intro j _
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k _; ring
  rw [hlhs]
  exact modEq_sum (Finset.range (p / 2 + 1)) _ _ _ (fun j hj =>
    sum_alt_choose_sq_modEq p hp2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))

/-! ### Part 2: Legendre polynomials, Clausen-Legendre identity, and central binomials mod $p^2$ -/

/-- Shifted Legendre polynomial $P_n(2u + 1) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k} u^k$. -/
noncomputable def legendrePolyU (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1), C ((n.choose k * (n + k).choose k : ℕ) : ℚ) * X ^ k

/-- Classical Legendre polynomial $P_n(Y) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k} \left(\frac{Y-1}{2}\right)^k$. -/
noncomputable def legendrePoly (n : ℕ) : Polynomial ℚ :=
  (legendrePolyU n).comp ((1 / 2 : ℚ) • (X - 1))

/-- Cleared-denominator integer Legendre polynomial $2^n P_n(Y) = \sum_{k=0}^n \binom{n}{k}^2 (Y-1)^k (Y+1)^{n-k}$. -/
noncomputable def intLegendre (n : ℕ) : Polynomial ℤ :=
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
    · have hne : k ≠ j := Ne.symm hjk
      simp [hjk, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]

private lemma mul_choose_succ (n k : ℕ) :
    (k + 1) * (n + 1).choose (k + 1) = (n + 1) * n.choose k := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => simp
    | succ k =>
      have h0 : Nat.choose 1 (k + 2) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h1 : Nat.choose 0 (k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0, h1]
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
      have hsub1 : m + 1 - 1 - k = m - k := by omega
      have hsub2 : m - (m - k) = k := by omega
      rw [hsub1, hsub2, Nat.choose_symm hkm]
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
    · have hlt : n - k < m - k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]; ring
    · have hlt : n < k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt]; ring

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
  · have hsplit : n + 1 = (m + 1) + (n - m) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range (n - m),
        (if m + 1 + x ≤ m then ((n.choose (m + 1 + x) * n.choose (m + 1 + x) *
          (n - (m + 1 + x)).choose (m - (m + 1 + x)) : ℕ) : ℚ) else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _; simp [show ¬ m + 1 + x ≤ m by omega]
    rw [hz, add_zero]
    have h1 : ∑ k ∈ Finset.range (m + 1),
        (if k ≤ m then ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) else 0) =
        ∑ k ∈ Finset.range (m + 1), ((n.choose k * n.choose k * (n - k).choose (m - k) : ℕ) : ℚ) := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      simp [Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)]
    rw [h1, ← Nat.cast_sum, sum_choose_sq_mul_choose_sub]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, Nat.cast_zero]
    apply Finset.sum_eq_zero
    intro k hk
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [show k ≤ m by omega, ↓reduceIte]
    have hlt : n - k < m - k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt]
    simp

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
  have hhalf : ∀ a : ℕ, (1 / 2 : ℚ) ^ a = ((2 : ℚ) ^ a)⁻¹ := by
    intro a; rw [one_div, inv_pow]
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
  have hs1 : n + 1 - 1 - k = n - k := by omega
  have hs2 : n - (n - k) = k := by omega
  rw [hs1, hs2, Nat.choose_symm hkn]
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
    apply Finset.sum_eq_zero
    intro k _
    rw [zero_pow (Nat.succ_ne_zero k), mul_zero]
  rw [hz, zero_add]
  simp

private lemma intLegendre_eval_zero_odd (r : ℕ) :
    (intLegendre (2 * r + 1)).eval 0 = 0 := by
  have h := congrArg (fun P : Polynomial ℤ => P.eval 0) (intLegendre_comp_neg (2 * r + 1))
  simp only [eval_comp, eval_neg, eval_X, neg_zero, eval_smul, smul_eq_mul] at h
  have hpow : (-1 : ℤ) ^ (2 * r + 1) = -1 := by
    rw [pow_succ, pow_mul]; norm_num
  rw [hpow] at h
  omega

private lemma intLegendre_eval_zero_even (r : ℕ) :
    (intLegendre (2 * r)).eval 0 = (-1 : ℤ) ^ r * ((2 * r).choose r : ℤ) := by
  unfold intLegendre
  simp only [eval_finsetSum, eval_mul, eval_C, eval_pow, eval_sub, eval_add, eval_X, eval_one,
    zero_sub, zero_add, one_pow, mul_one]
  rw [← sum_neg_one_pow_choose_sq r]
  refine Finset.sum_congr rfl ?_
  intro k _; ring

/-- Legendre differential equation in shifted variable $u = (Y - 1)/2$:
$u(u+1) P_u'' + (2u+1) P_u' = n(n+1) P_u$. -/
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
        have hadd : n + (k + 1) = n + k + 1 := by omega
        rw [hadd]
        calc (k + 1) ^ 2 * (n.choose (k + 1) * (n + k + 1).choose (k + 1))
            = ((k + 1) * n.choose (k + 1)) * ((k + 1) * (n + k + 1).choose (k + 1)) := by ring
          _ = ((n - k) * n.choose k) * ((n + k + 1) * (n + k).choose k) := by rw [h1, h2]
          _ = (n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) := by ring
      have hq : (((k + 1) ^ 2 * (n.choose (k + 1) * (n + (k + 1)).choose (k + 1)) : ℕ) : ℚ) =
          (((n - k) * (n + k + 1) * (n.choose k * (n + k).choose k) : ℕ) : ℚ) := by
        exact_mod_cast hnat
      push_cast [Nat.cast_sub hkn] at hq ⊢
      linarith
    · have hlt1 : n < k + 1 := by omega
      have hlt2 : n < k := by omega
      rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
      simp
  dsimp only [P]
  cases k with
  | zero =>
    simp only [Nat.not_le_of_lt (show 0 < 2 by omega), Nat.not_le_of_lt (show 0 < 1 by omega),
      ↓reduceIte, zero_add, Nat.cast_zero, mul_zero, zero_mul, add_zero, coeff_legendrePolyU] at ha_step ⊢
    push_cast at ha_step ⊢
    linarith
  | succ k =>
    cases k with
    | zero =>
      simp only [show ¬ 2 ≤ 1 by omega, show 1 ≤ 1 by omega, ↓reduceIte, Nat.sub_self,
        zero_add, coeff_legendrePolyU] at ha_step ⊢
      push_cast at ha_step ⊢
      linarith
    | succ k =>
      simp only [show 2 ≤ k + 2 by omega, show 1 ≤ k + 2 by omega, ↓reduceIte,
        show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega, coeff_legendrePolyU] at ha_step ⊢
      push_cast at ha_step ⊢
      linarith

/-- Classical Legendre differential equation:
$(Y^2 - 1) P_n''(Y) + 2 Y P_n'(Y) = n(n+1) P_n(Y)$. -/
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
    unfold legendrePoly
    rw [derivative_comp, hdu]
  have hd2 : derivative (derivative (legendrePoly n)) =
      C (1 / 4 : ℚ) * (derivative (derivative (legendrePolyU n))).comp u := by
    rw [hd1, derivative_mul, derivative_C, zero_mul, zero_add, derivative_comp, hdu]
    rw [← mul_assoc, ← map_mul]
    norm_num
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
    calc 2 * (C (1 / 2 : ℚ) * (X - 1)) + 1
        = (2 * C (1 / 2 : ℚ)) * (X - 1) + 1 := by ring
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

/-- Third-order ODE for the square $W = P^2$ of any solution $P$ of the Legendre ODE. -/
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
    rw [hW1, derivative_mul, derivative_mul, derivative_ofNat]
    ring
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
    simp only [Nat.cast_ofNat, hC2]
    ring
  have hdR : derivative ((X ^ 2 - 1) * derivative (derivative W) + 2 * X * derivative W -
      2 * C lam * W) =
      (X ^ 2 - 1) * derivative (derivative (derivative W)) +
        4 * X * derivative (derivative W) + (2 - 2 * C lam) * derivative W := by
    rw [derivative_sub, derivative_add, derivative_mul, derivative_mul, derivative_mul,
      derivative_sub, derivative_pow, derivative_X, derivative_one, derivative_mul,
      derivative_ofNat, derivative_mul, derivative_ofNat, derivative_C]
    simp only [Nat.cast_ofNat, hC2]
    ring
  rw [hdL, hdR] at hdiff
  have hL_simp : 4 * X * (derivative P) ^ 2 + 4 * (X ^ 2 - 1) * derivative P * derivative (derivative P) =
      -4 * X * (derivative P) ^ 2 + 2 * C lam * derivative W := by
    rw [hW1]
    linear_combination 4 * derivative P * hP2
  rw [hL_simp] at hdiff
  linear_combination (X ^ 2 - 1) * hdiff.symm - 2 * X * hkey

/-- Third-order Clausen differential operator on $F(z)$ where $W(Y) = F((Y^2 - 1)/4)$. -/
noncomputable def clausenOp (n : ℕ) (F : Polynomial ℚ) : Polynomial ℚ :=
  let lam : ℚ := ((n * (n + 1) : ℕ) : ℚ)
  X ^ 2 * (4 * X + 1) * derivative (derivative (derivative F)) +
    (18 * X ^ 2 + 3 * X) * derivative (derivative F) +
    ((12 - 4 * C lam) * X + 1) * derivative F -
    2 * C lam * F

private lemma clausenOp_sub (n : ℕ) (F G : Polynomial ℚ) :
    clausenOp n (F - G) = clausenOp n F - clausenOp n G := by
  unfold clausenOp
  simp only [derivative_sub]
  ring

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
      unfold clausenOp
      dsimp only
      simp only [sub_comp, add_comp, mul_comp, pow_comp, X_comp, C_comp, one_comp, ofNat_comp,
        Nat.cast_ofNat]
      rfl
    rw [hL]
    have hode' :
        (4 * z) ^ 2 * (C (3 / 4 : ℚ) * X * (derivative (derivative F)).comp z +
          C (1 / 8 : ℚ) * X ^ 3 * (derivative (derivative (derivative F))).comp z) +
        6 * X * (4 * z) * (C (1 / 2 : ℚ) * (derivative F).comp z +
          C (1 / 4 : ℚ) * X ^ 2 * (derivative (derivative F)).comp z) +
        (2 * (4 * z) + 4 * X ^ 2 - 4 * C lam * (4 * z)) * (C (1 / 2 : ℚ) * X * (derivative F).comp z) -
        4 * C lam * X * F.comp z = 0 := by
      have := hode
      dsimp only at this
      rw [hd3, hd2, hd1, hz_sub] at this
      exact this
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
    intro h0
    have := congrArg (fun R : Polynomial ℚ => R.coeff 1) h0
    simp at this
  have hcz : (clausenOp n F).comp z = 0 := (mul_eq_zero.mp hcomp_zero).resolve_left h2Xne
  by_contra hne
  have hinf : Set.Infinite (Set.range (fun k : ℕ => ((k : ℚ) ^ 2 - 1) / 4)) := by
    refine Set.infinite_range_of_injective ?_
    intro a b hab
    have hsq : (a : ℚ) ^ 2 = (b : ℚ) ^ 2 := by linarith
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
  unfold clausenOp
  dsimp only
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
  have h4 : 2 * C lam * F = C (2 * lam) * F := by
    simp only [map_mul, map_ofNat]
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

/-- The Clausen polynomial $Q_n(z) = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\binom{2k}{k} z^k$. -/
noncomputable def clausenPoly (n : ℕ) : Polynomial ℚ :=
  ∑ k ∈ Finset.range (n + 1),
    C ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) * X ^ k

private lemma coeff_clausenPoly (n k : ℕ) :
    (clausenPoly n).coeff k = ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) := by
  unfold clausenPoly
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (n + 1),
      (C ((n.choose j * (n + j).choose j * (2 * j).choose j : ℕ) : ℚ) * X ^ j).coeff k =
        if j = k then ((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℚ) else 0 := by
    intro j _
    rw [coeff_C_mul, coeff_X_pow]
    by_cases hjk : j = k
    · subst hjk; simp
    · have hne : k ≠ j := Ne.symm hjk
      simp [hjk, hne]
  rw [Finset.sum_congr rfl hterm]
  by_cases hkn : k ≤ n
  · rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]
  · rw [Nat.choose_eq_zero_of_lt (by omega), zero_mul, zero_mul, Nat.cast_zero]
    rw [Finset.sum_ite_eq' (Finset.range (n + 1)) k]
    simp [Finset.mem_range, hkn]

private lemma central_choose_succ_mul (k : ℕ) :
    (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
  have h3 : (2 * k + 1).choose k * (k + 1) = (2 * k + 1) * (2 * k).choose k := by
    have hs := Nat.choose_symm (show k ≤ 2 * k + 1 by omega)
    have hsub : 2 * k + 1 - k = k + 1 := by omega
    rw [hsub] at hs
    rw [← hs]
    have h4 := mul_choose_succ (2 * k) k
    linarith
  have h4 : (2 * (k + 1)).choose (k + 1) * (k + 1) = (2 * k + 2) * (2 * k + 1).choose k := by
    have hadd : 2 * (k + 1) = (2 * k + 1) + 1 := by omega
    rw [hadd]
    have h5 := mul_choose_succ (2 * k + 1) k
    linarith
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
      have hadd : n + (k + 1) = n + k + 1 := by omega
      rw [hadd]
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
    push_cast [Nat.cast_sub hkn] at hq ⊢
    linarith
  · have hlt1 : n < k + 1 := by omega
    have hlt2 : n < k := by omega
    rw [Nat.choose_eq_zero_of_lt hlt1, Nat.choose_eq_zero_of_lt hlt2]
    simp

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
      · have hne : m ≠ 2 * k := Ne.symm hkm
        simp [hkm, hne]
    rw [Finset.sum_congr rfl hterm]
    rcases Nat.even_or_odd m with ⟨r, hr⟩ | ⟨r, hr⟩
    · have hm : m = 2 * r := by omega
      subst hm
      by_cases hrle : r ≤ W.natDegree / 2
      · have hsum : ∑ k ∈ Finset.range (W.natDegree / 2 + 1),
            (if 2 * k = 2 * r then W.coeff (2 * r) else 0) =
            ∑ k ∈ Finset.range (W.natDegree / 2 + 1),
            (if k = r then W.coeff (2 * r) else 0) := by
          refine Finset.sum_congr rfl ?_
          intro k _; simp [show 2 * k = 2 * r ↔ k = r by omega]
        rw [hsum, Finset.sum_ite_eq' (Finset.range (W.natDegree / 2 + 1)) r]
        simp [Finset.mem_range, hrle]
      · have hgt : W.natDegree < 2 * r := by omega
        rw [coeff_eq_zero_of_natDegree_lt hgt]
        apply Finset.sum_eq_zero
        intro k hk
        have hkle : k ≤ W.natDegree / 2 := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        simp [show 2 * k ≠ 2 * r by omega]
    · subst hr
      have hodd0 : W.coeff (2 * r + 1) = 0 := by
        have h := congrArg (fun R : Polynomial ℚ => R.coeff (2 * r + 1)) heven
        rw [coeff_comp_neg_X_eq] at h
        have hpow : (-1 : ℚ) ^ (2 * r + 1) = -1 := by rw [pow_succ, pow_mul]; norm_num
        rw [hpow] at h
        linarith
      rw [hodd0]
      apply Finset.sum_eq_zero
      intro k _
      simp [show 2 * k ≠ 2 * r + 1 by omega]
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

/-- **Polynomial Clausen-Legendre identity over $\mathbb{Q}$:**
$P_n(Y)^2 = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\binom{2k}{k} \left(\frac{Y^2 - 1}{4}\right)^k$. -/
theorem clausen_legendre_rat (n : ℕ) :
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
    dsimp only
    rw [hF]
    exact sq_ode_of_legendre_ode (legendrePoly n) ((n * (n + 1) : ℕ) : ℚ) (legendrePoly_ode n)
  have hE_op : clausenOp n E = 0 := by
    rw [clausenOp_sub, hF_op, clausenOp_clausenPoly, sub_self]
  have hE0_coeff : E.coeff 0 = 0 := by
    have heF : F.eval 0 = 1 := by
      have h := congrArg (fun R : Polynomial ℚ => R.eval 1) hF
      simp only [eval_comp, eval_mul, eval_C, eval_sub, eval_pow, eval_X, eval_one,
        one_pow, sub_self, mul_zero, legendrePoly_eval_one] at h
      exact h
    have heQ : (clausenPoly n).eval 0 = 1 := by
      rw [← coeff_zero_eq_eval_zero, coeff_clausenPoly]
      simp
    rw [coeff_zero_eq_eval_zero, eval_sub, heF, heQ, sub_self]
  ext k
  rw [coeff_zero]
  induction k with
  | zero => exact hE0_coeff
  | succ k ih =>
    have hc := congrArg (fun R : Polynomial ℚ => R.coeff k) hE_op
    rw [coeff_clausenOp, coeff_zero, ih, mul_zero, add_zero] at hc
    have hne : (((k + 1) ^ 3 : ℕ) : ℚ) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hc).resolve_left hne

/-- **Integer Clausen-Legendre polynomial identity in $\mathbb{Z}[Y]$:**
$(2^n P_n(Y))^2 = \sum_{k=0}^n \binom{n}{k}\binom{n+k}{k}\binom{2k}{k} 4^{n-k} (Y^2 - 1)^k$. -/
theorem clausen_legendre_int (n : ℕ) :
    (intLegendre n) ^ 2 =
      ∑ k ∈ Finset.range (n + 1),
        C (((n.choose k * (n + k).choose k * (2 * k).choose k : ℕ) : ℤ) * (4 : ℤ) ^ (n - k)) *
          (X ^ 2 - 1) ^ k := by
  have hmap_inj : Function.Injective (Polynomial.map (Int.castRingHom ℚ)) :=
    Polynomial.map_injective (Int.castRingHom ℚ) Int.cast_injective
  apply hmap_inj
  rw [Polynomial.map_pow, map_intLegendre, smul_pow, clausen_legendre_rat,
    Polynomial.map_sum]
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
  have h4n : ((2 : ℚ) ^ n) ^ 2 = (4 : ℚ) ^ n := by
    rw [← pow_mul, mul_comm, pow_mul]; norm_num
  have h4split : (4 : ℚ) ^ n = (4 : ℚ) ^ (n - k) * (4 : ℚ) ^ k := by
    rw [← pow_add, Nat.sub_add_cancel hkn]
  rw [h4n, h4split, one_div, inv_pow]
  field_simp

/-- Central binomial congruence modulo $p^2$ for any odd prime $p = 2h + 1$ and $0 \le j \le h$:
$\binom{2j}{j}^2 \equiv (-16)^j \binom{h}{j} \binom{h+j}{j} \pmod{p^2}$. -/
lemma central_choose_sq_modEq_half (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (j : ℕ)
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
      have hc : Nat.Coprime ((j + 1) ^ 2) (p ^ 2) := by
        refine Nat.Coprime.pow 2 2 ?_
        exact (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt (Nat.succ_pos j) hjp)).symm
      exact_mod_cast hc.isCoprime
    apply modEq_cancel_left_of_coprime hj_coprime
    have hL : (((j + 1 : ℕ) : ℤ) ^ 2) * ((2 * (j + 1)).choose (j + 1) : ℤ) ^ 2 =
        4 * (2 * (j : ℤ) + 1) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
      have hnat : ((j + 1) * (2 * (j + 1)).choose (j + 1) : ℕ) = 2 * (2 * j + 1) * (2 * j).choose j :=
        central_choose_succ_mul j
      have hz : (((j + 1 : ℕ) : ℤ) * ((2 * (j + 1)).choose (j + 1) : ℤ)) =
          2 * (2 * (j : ℤ) + 1) * ((2 * j).choose j : ℤ) := by
        exact_mod_cast hnat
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
        push_cast [Nat.cast_sub (show j ≤ h by omega)] at hq
        exact hq
      have hz2 : ((j + 1 : ℕ) : ℤ) * ((h + (j + 1)).choose (j + 1) : ℤ) =
          ((h : ℤ) + (j : ℤ) + 1) * ((h + j).choose j : ℤ) := by
        have hadd : h + (j + 1) = h + j + 1 := by omega
        rw [hadd]
        have hq : (((j + 1) * (h + j + 1).choose (j + 1) : ℕ) : ℤ) =
            (((h + j + 1) * (h + j).choose j : ℕ) : ℤ) := by
          exact_mod_cast h2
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
      have hm := hquad.mul_left (-4 : ℤ)
      simpa [mul_neg, neg_neg] using hm
    exact h1.trans (h2.symm.mul_right _)

/-! ### Part 3: The quadratic extension $R[\sqrt{-7}]$, Landen transformation, and main theorem -/

/-- The quadratic ring extension $R[s]/(s^2 + 7)$ represented by pairs `(re, im)`. -/
@[ext]
structure QuadNeg7 (R : Type*) where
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

lemma ofNat_re (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadNeg7 R).re = OfNat.ofNat n := rfl
lemma ofNat_im (n : ℕ) [n.AtLeastTwo] :
    (OfNat.ofNat n : QuadNeg7 R).im = 0 := rfl

/-- Canonical ring homomorphism $R \to R[\sqrt{-7}]$. -/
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

/-- Functorial ring homomorphism $R[\sqrt{-7}] \to S[\sqrt{-7}]$ induced by $f : R \to+* S$. -/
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

end Ring

private lemma sq_re_dvd_of_map_eq_zero (z : QuadNeg7 ℤ) (p : ℕ)
    (hz : QuadNeg7.map (Int.castRingHom (ZMod p)) z = 0) :
    (p : ℤ) ^ 2 ∣ (z * z).re := by
  have hre0 : (z.re : ZMod p) = 0 := by
    have := congrArg QuadNeg7.re hz
    simpa using this
  have him0 : (z.im : ZMod p) = 0 := by
    have := congrArg QuadNeg7.im hz
    simpa using this
  obtain ⟨a, ha⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.re p).mp hre0
  obtain ⟨b, hb⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd z.im p).mp him0
  refine ⟨a ^ 2 - 7 * b ^ 2, ?_⟩
  simp only [mul_re, ha, hb]
  ring

private lemma charP_quadNeg7 (p : ℕ) : CharP (QuadNeg7 (ZMod p)) p := by
  constructor
  intro n
  constructor
  · intro hn
    have hre : (n : ZMod p) = 0 := by
      have := congrArg QuadNeg7.re hn
      simpa using this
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
        have hre2 : a.re ^ 2 = 0 := by simpa using h0
        have hre0 : a.re = 0 := eq_zero_of_pow_eq_zero hre2
        exact ha (by ext <;> assumption)
      · apply hnsq
        refine ⟨a.re * a.im⁻¹, ?_⟩
        have h1 : a.re ^ 2 = -7 * a.im ^ 2 := by linear_combination h0
        have him2 : a.im ^ 2 ≠ 0 := pow_ne_zero 2 him
        calc (-7 : ZMod p) = (-7 * a.im ^ 2) * (a.im ^ 2)⁻¹ := by
              rw [mul_assoc, mul_inv_cancel₀ him2, mul_one]
          _ = a.re ^ 2 * (a.im ^ 2)⁻¹ := by rw [← h1]
          _ = (a.re * a.im⁻¹) * (a.re * a.im⁻¹) := by
              rw [sq, sq, mul_inv]; ring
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
  have hx : x = toQuad (ZMod p) x.re + toQuad (ZMod p) x.im * ⟨0, 1⟩ := by
    ext <;> simp
  have hto_pow : ∀ c : ZMod p, (toQuad (ZMod p) c) ^ p = toQuad (ZMod p) c := by
    intro c
    rw [← map_pow, ZMod.pow_card]
  have hs_sq : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ 2 = toQuad (ZMod p) (-7) := by
    ext <;> simp [sq]
  have hs_pow : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ p = ⟨0, -1⟩ := by
    have hstep : (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ p = (⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ (2 * (p / 2) + 1) :=
      congrArg ((⟨0, 1⟩ : QuadNeg7 (ZMod p)) ^ ·) h2h.symm
    rw [hstep, pow_succ, pow_mul, hs_sq, ← map_pow, hneg7]
    ext <;> simp
  rw [hx, add_pow_char, mul_pow, hto_pow, hto_pow, hs_pow]
  ext <;> simp

end QuadNeg7

/-- Evaluating the integer Clausen-Legendre identity at $3\sqrt{-7} \in \mathbb{Z}[\sqrt{-7}]$. -/
private lemma clausen_eval_3s (h : ℕ) :
    let z : QuadNeg7 ℤ := (intLegendre h).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩
    (z * z).re = (4 : ℤ) ^ h *
      ∑ j ∈ Finset.range (h + 1),
        (h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (-16 : ℤ) ^ j := by
  intro z
  have hsq : z * z = ((intLegendre h) ^ 2).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩ := by
    simp only [z, sq, eval₂_mul]
  rw [hsq, clausen_legendre_int h, eval₂_finsetSum]
  have hX2 : ((⟨0, 3⟩ : QuadNeg7 ℤ) ^ 2 - 1) = QuadNeg7.toQuad ℤ (-64) := by
    ext
    · simp only [sq, QuadNeg7.sub_re, QuadNeg7.mul_re, QuadNeg7.one_re, QuadNeg7.toQuad_re]
      norm_num
    · simp only [sq, QuadNeg7.sub_im, QuadNeg7.mul_im, QuadNeg7.one_im, QuadNeg7.toQuad_im]
      norm_num
  have hterm : ∀ j ∈ Finset.range (h + 1),
      (C (((h.choose j * (h + j).choose j * (2 * j).choose j : ℕ) : ℤ) * (4 : ℤ) ^ (h - j)) *
        (X ^ 2 - 1) ^ j).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩ =
      QuadNeg7.toQuad ℤ ((4 : ℤ) ^ h *
        ((h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (-16 : ℤ) ^ j)) := by
    intro j hj
    have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_X, eval₂_one, hX2]
    rw [← map_pow, ← map_mul]
    congr 1
    push_cast
    have h64 : (-64 : ℤ) ^ j = (4 : ℤ) ^ j * (-16 : ℤ) ^ j := by
      rw [← mul_pow]; norm_num
    have h4split : (4 : ℤ) ^ (h - j) * (4 : ℤ) ^ j = (4 : ℤ) ^ h := by
      rw [← pow_add, Nat.sub_add_cancel hjh]
    rw [h64]
    calc (h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (4 : ℤ) ^ (h - j) *
          ((4 : ℤ) ^ j * (-16 : ℤ) ^ j)
        = ((4 : ℤ) ^ (h - j) * (4 : ℤ) ^ j) *
            ((h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (-16 : ℤ) ^ j) := by ring
      _ = (4 : ℤ) ^ h *
            ((h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (-16 : ℤ) ^ j) := by
            rw [h4split]
  rw [Finset.sum_congr rfl hterm, ← map_sum, QuadNeg7.toQuad_re, ← Finset.mul_sum]

private lemma legendreSym_seven_two :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 (2 : ℤ) = 1 := by
  have h2ne : ((2 : ℤ) : ZMod 7) ≠ 0 := by decide
  have hsq : ((2 : ℤ) : ZMod 7) = (3 : ZMod 7) * (3 : ZMod 7) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [legendreSym.eq_one_iff 7 h2ne]
  exact ⟨3, hsq⟩

/-- If $(p/7) = -1$ for prime $p \neq 7$, then $p \neq 2$ and $(-7/p) = -1$. -/
private lemma legendre_neg_seven_eq_neg_one (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7)
    (hleg : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    p ≠ 2 ∧ legendreSym p (-7) = -1 := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : p.Prime := Fact.out
  have hp2 : p ≠ 2 := by
    intro h2
    subst h2
    have hval : legendreSym 7 (2 : ℤ) = 1 := legendreSym_seven_two
    have hleg' : legendreSym 7 (2 : ℤ) = -1 := by simpa using hleg
    omega
  refine ⟨hp2, ?_⟩
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 7) hp2 (by decide) hp7
  have h72 : 7 / 2 = 3 := by decide
  rw [h72] at hqr
  have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    have hpow := legendreSym.eq_pow p (-1)
    have h1 : ((legendreSym p (-1) : ℤ) : ZMod p) = (((-1 : ℤ) ^ (p / 2) : ℤ) : ZMod p) := by
      simpa using hpow
    have hne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
      intro heq
      have h20 : (2 : ZMod p) = 0 := by linear_combination heq
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hneg1_ne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      simp at h0
    rcases legendreSym.eq_one_or_neg_one (p := p) (a := (-1 : ℤ)) hneg1_ne0 with h | h
    · rw [h] at h1 ⊢
      rcases Nat.even_or_odd (p / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]; norm_num
      · exfalso
        rw [hk, pow_succ, pow_mul] at h1
        norm_num at h1
        exact hne h1
    · rw [h] at h1 ⊢
      rcases Nat.even_or_odd (p / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso
        rw [hk, ← two_mul, pow_mul] at h1
        norm_num at h1
        exact hne h1.symm
      · rw [hk, pow_succ, pow_mul]; norm_num
  have hmul : legendreSym p (-7) = legendreSym p (-1) * legendreSym p 7 := by
    rw [show (-7 : ℤ) = (-1 : ℤ) * 7 by norm_num, legendreSym.mul]
  have hpow3 : (-1 : ℤ) ^ (p / 2 * 3) = (-1 : ℤ) ^ (p / 2) := by
    rw [mul_comm, pow_mul]; norm_num
  rw [hpow3] at hqr
  have hp7_val : legendreSym p 7 = -((-1 : ℤ) ^ (p / 2)) := by
    have hleg' : legendreSym 7 (p : ℤ) = -1 := hleg
    simp only [Nat.cast_ofNat] at hqr
    rw [hleg'] at hqr
    linarith
  rw [hmul, hneg1, hp7_val]
  have hsq : (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) = 1 := by
    rw [← mul_pow]; norm_num
  calc (-1 : ℤ) ^ (p / 2) * -((-1 : ℤ) ^ (p / 2))
      = -((-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2)) := by ring
    _ = -1 := by rw [hsq]

/-- The Hasse invariant polynomial $H_h(X) = \sum_{k=0}^h \binom{h}{k}^2 X^k \in \mathbb{F}_p[X]$. -/
noncomputable def hassePoly (p : ℕ) : Polynomial (ZMod p) :=
  ∑ k ∈ Finset.range (p / 2 + 1), C (((p / 2).choose k : ZMod p) ^ 2) * X ^ k

private lemma coeff_hassePoly (p k : ℕ) :
    (hassePoly p).coeff k = if k ≤ p / 2 then (((p / 2).choose k : ZMod p) ^ 2) else 0 := by
  unfold hassePoly
  rw [finsetSum_coeff]
  have hterm : ∀ j ∈ Finset.range (p / 2 + 1),
      (C (((p / 2).choose j : ZMod p) ^ 2) * X ^ j).coeff k =
        if j = k then (((p / 2).choose k : ZMod p) ^ 2) else 0 := by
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
      have hdvd := (ZMod.natCast_eq_zero_iff (b + 1) p).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos b) hbp hdvd
    apply mul_left_cancel₀ hb_ne
    have h1 : ((b + 1 : ℕ) : ZMod p) * ((p - 1 - a).choose (b + 1) : ZMod p) =
        (((p - 1 - a - b : ℕ) : ZMod p)) * ((p - 1 - a).choose b : ZMod p) := by
      have hnat : (b + 1) * (p - 1 - a).choose (b + 1) = (p - 1 - a - b) * (p - 1 - a).choose b := by
        have := Nat.choose_succ_right_eq (p - 1 - a) b; linarith
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
    have h2 : ((b + 1 : ℕ) : ZMod p) * ((a + (b + 1)).choose (b + 1) : ZMod p) =
        (((a + b + 1 : ℕ) : ZMod p)) * ((a + b).choose b : ZMod p) := by
      have hadd : a + (b + 1) = (a + b) + 1 := by omega
      rw [hadd]
      have hnat := mul_choose_succ (a + b) b
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
    have hsub_mod : ((p - 1 - a - b : ℕ) : ZMod p) = -(((a + b + 1 : ℕ) : ZMod p)) := by
      have hsum : (p - 1 - a - b) + (a + b + 1) = p := by omega
      have hz : (((p - 1 - a - b) + (a + b + 1) : ℕ) : ZMod p) = 0 := by
        rw [hsum, ZMod.natCast_self]
      rw [Nat.cast_add] at hz
      linear_combination hz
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
      have hdvd := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos k) hkp hdvd
    apply mul_left_cancel₀ hk_ne
    have h1 : ((k + 1 : ℕ) : ZMod p) * (h.choose (k + 1) : ZMod p) =
        ((h - k : ℕ) : ZMod p) * (h.choose k : ZMod p) := by
      have hnat : (k + 1) * h.choose (k + 1) = (h - k) * h.choose k := by
        have := Nat.choose_succ_right_eq h k; linarith
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
    have h2 : ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p) =
        2 * (2 * (k : ZMod p) + 1) * ((2 * k).choose k : ZMod p) := by
      have hnat := central_choose_succ_mul k
      simpa only [Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat, Nat.cast_one] using
        congrArg (Nat.cast : ℕ → ZMod p) hnat
    have h4sub : (4 : ZMod p) * ((h - k : ℕ) : ZMod p) = -(2 * (2 * (k : ZMod p) + 1)) := by
      have hsum : 2 * (h - k) + (2 * k + 1) = p := by omega
      have hz : ((2 * (h - k) + (2 * k + 1) : ℕ) : ZMod p) = 0 := by
        rw [hsum, ZMod.natCast_self]
      push_cast at hz
      linear_combination 2 * hz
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

/-- Functional equation $H_h(1 - X) = (-1)^h H_h(X)$ in $\mathbb{F}_p[X]$. -/
private lemma hassePoly_one_sub (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (hassePoly p).comp (1 - X) = (-1 : ZMod p) ^ (p / 2) • hassePoly p := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  set h := p / 2
  have h2h : 2 * h + 1 = p := by omega
  ext m
  rw [coeff_smul, smul_eq_mul, coeff_hassePoly]
  unfold hassePoly
  rw [Polynomial.sum_comp, finsetSum_coeff]
  have hterm : ∀ k ∈ Finset.range (h + 1),
      ((C ((h.choose k : ZMod p) ^ 2) * X ^ k).comp (1 - X)).coeff m =
        (-1 : ZMod p) ^ m * ((h.choose k * h.choose k * k.choose m : ℕ) : ZMod p) := by
    intro k _
    simp only [mul_comp, C_comp, pow_comp, X_comp, coeff_C_mul]
    have hpow : ((1 - X : Polynomial (ZMod p)) ^ k).coeff m = (-1 : ZMod p) ^ m * (k.choose m : ZMod p) := by
      have hmap_pow : ((1 - X : Polynomial ℤ) ^ k).map (Int.castRingHom (ZMod p)) =
          (1 - X : Polynomial (ZMod p)) ^ k := by simp
      rw [← hmap_pow, coeff_map, coeff_one_sub_X_pow]
      simp only [Int.coe_castRingHom, Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
        Int.cast_natCast]
    rw [hpow]; push_cast; ring
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← Nat.cast_sum]
  by_cases hmh : m ≤ h
  · have hmh' : m ≤ p / 2 := hmh
    simp only [hmh', ↓reduceIte]
    have hsum_nat : ∑ k ∈ Finset.range (h + 1), h.choose k * h.choose k * k.choose m =
        h.choose m * (2 * h - m).choose (h - m) := by
      have hsplit : h + 1 = m + (h - m + 1) := by omega
      rw [hsplit, Finset.sum_range_add]
      have hz : ∑ k ∈ Finset.range m, h.choose k * h.choose k * k.choose m = 0 := by
        apply Finset.sum_eq_zero
        intro k hk
        rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hk)]
        ring
      rw [hz, zero_add]
      have hstep : ∑ t ∈ Finset.range (h - m + 1),
          h.choose (m + t) * h.choose (m + t) * (m + t).choose m =
          h.choose m * ∑ t ∈ Finset.range (h - m + 1), h.choose (h - m - t) * (h - m).choose t := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro t ht
        have ht_le : t ≤ h - m := Nat.lt_succ_iff.mp (Finset.mem_range.mp ht)
        have hmth : m + t ≤ h := by omega
        have h1 : h.choose (m + t) * (m + t).choose m = h.choose m * (h - m).choose (m + t - m) :=
          Nat.choose_mul (Nat.le_add_right m t)
        have hsub1 : m + t - m = t := by omega
        have hsub2 : h - (m + t) = h - m - t := by omega
        rw [hsub1] at h1
        have hsym : h.choose (m + t) = h.choose (h - m - t) := by
          rw [← hsub2]; exact (Nat.choose_symm hmth).symm
        calc h.choose (m + t) * h.choose (m + t) * (m + t).choose m
            = h.choose (m + t) * (h.choose (m + t) * (m + t).choose m) := by ring
          _ = h.choose (m + t) * (h.choose m * (h - m).choose t) := by rw [h1]
          _ = h.choose m * (h.choose (h - m - t) * (h - m).choose t) := by rw [hsym]; ring
      rw [hstep, vandermonde_sum_choose]
      congr 2; omega
    rw [hsum_nat, Nat.cast_mul]
    have h2hm : 2 * h - m = p - 1 - m := by omega
    rw [h2hm, choose_p_sub_one_sub_mod_p p m (h - m) (by omega)]
    have hadd_sub : m + (h - m) = h := by omega
    rw [hadd_sub, Nat.choose_symm hmh]
    have hpow : (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ (h - m) = (-1 : ZMod p) ^ h := by
      rw [← pow_add, Nat.add_sub_cancel' hmh]
    calc (-1 : ZMod p) ^ m * ((h.choose m : ZMod p) * ((-1 : ZMod p) ^ (h - m) * (h.choose m : ZMod p)))
        = ((-1 : ZMod p) ^ m * (-1 : ZMod p) ^ (h - m)) * (h.choose m : ZMod p) ^ 2 := by ring
      _ = (-1 : ZMod p) ^ h * (h.choose m : ZMod p) ^ 2 := by rw [hpow]
  · have hmh' : ¬ m ≤ p / 2 := hmh
    simp only [hmh', ↓reduceIte]
    have hz : ∑ k ∈ Finset.range (h + 1), h.choose k * h.choose k * k.choose m = 0 := by
      apply Finset.sum_eq_zero
      intro k hk
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [Nat.choose_eq_zero_of_lt (show k < m by omega)]
      ring
    rw [hz, Nat.cast_zero, mul_zero, mul_zero]

/-- **Landen quadratic transformation over $\mathbb{F}_p[X]$:**
$\sum_{k=0}^h \binom{h}{k}^2 (4X)^k (1 + X)^{2h - 2k} = H_h(X^2)$ for every odd prime $p = 2h + 1$. -/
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
    intro m
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl ?_
    intro k _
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
    intro m
    unfold hassePoly
    rw [Polynomial.sum_comp, finsetSum_coeff]
    have hterm : ∀ k ∈ Finset.range (h + 1),
        ((C ((h.choose k : ZMod p) ^ 2) * X ^ k).comp (X ^ 2)).coeff m =
          if 2 * k = m then ((h.choose k : ZMod p) ^ 2) else 0 := by
      intro k _
      simp only [mul_comp, C_comp, pow_comp, X_comp, ← pow_mul, coeff_C_mul, coeff_X_pow]
      by_cases hkm : 2 * k = m
      · subst hkm; simp
      · have hne : m ≠ 2 * k := Ne.symm hkm
        simp [hkm, hne]
    rw [Finset.sum_congr rfl hterm]
    by_cases hm : m % 2 = 0 ∧ m / 2 ≤ h
    · simp only [hm, and_self, ↓reduceIte]
      have hsum : ∑ k ∈ Finset.range (h + 1),
          (if 2 * k = m then (h.choose k : ZMod p) ^ 2 else 0) =
          ∑ k ∈ Finset.range (h + 1),
          (if k = m / 2 then (h.choose (m / 2) : ZMod p) ^ 2 else 0) := by
        refine Finset.sum_congr rfl ?_
        intro k _
        by_cases hkeq : k = m / 2
        · subst hkeq; simp [show 2 * (m / 2) = m by omega]
        · simp [hkeq, show 2 * k ≠ m by omega]
      rw [hsum, Finset.sum_ite_eq' (Finset.range (h + 1)) (m / 2)]
      simp [Finset.mem_range, hm.2]
    · simp only [hm, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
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
      refine pow_ne_zero m ?_
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff 4 p).mp (by simpa using h0)
      have h2 : p ∣ 2 := (hp.dvd_mul.mp (by simpa [show 4 = 2 * 2 by decide] using hdvd)).elim id id
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h2)
    apply mul_left_cancel₀ h4ne
    have hsplit : h + 1 = (m + 1) + (h - m) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hz : ∑ x ∈ Finset.range (h - m),
        (if m + 1 + x ≤ m then
          (h.choose (m + 1 + x) : ZMod p) ^ 2 * (4 : ZMod p) ^ (m + 1 + x) *
            ((2 * h - 2 * (m + 1 + x)).choose (m - (m + 1 + x)) : ZMod p)
        else 0) = 0 := by
      apply Finset.sum_eq_zero
      intro x _; simp [show ¬ m + 1 + x ≤ m by omega]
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
        have h2hsub : 2 * h - 2 * k = p - 1 - 2 * k := by omega
        rw [h2hsub, choose_p_sub_one_sub_mod_p p (2 * k) (m - k) (by omega)]
        have hadd : 2 * k + (m - k) = m + k := by omega
        have hsym : (m + k).choose (m - k) = (m + k).choose (2 * k) := by
          have hs := Nat.choose_symm (show m - k ≤ m + k by omega)
          have hsub : m + k - (m - k) = 2 * k := by omega
          rw [hsub] at hs; exact hs.symm
        rw [hadd, hsym]
      have hcomb : ((m + k).choose (2 * k) : ZMod p) * ((2 * k).choose k : ZMod p) =
          (m.choose k : ZMod p) * ((m + k).choose k : ZMod p) := by
        have hnat : (m + k).choose (2 * k) * (2 * k).choose k = (m + k).choose k * m.choose k := by
          have h1 := Nat.choose_mul (n := m + k) (show k ≤ 2 * k by omega)
          have hsub1 : m + k - k = m := by omega
          have hsub2 : 2 * k - k = k := by omega
          rw [hsub1, hsub2] at h1
          exact h1
        have hz_comb : (((m + k).choose (2 * k) * (2 * k).choose k : ℕ) : ZMod p) =
            (((m + k).choose k * m.choose k : ℕ) : ZMod p) :=
          congrArg (Nat.cast : ℕ → ZMod p) hnat
        push_cast at hz_comb; linear_combination hz_comb
      have h4split : (4 : ZMod p) ^ m = (4 : ZMod p) ^ (m - k) * (4 : ZMod p) ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkm]
      have hneg_split : (-1 : ZMod p) ^ (m - k) = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := by
        have hsq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
          rw [← mul_pow]; norm_num
        calc (-1 : ZMod p) ^ (m - k)
            = (-1 : ZMod p) ^ (m - k) * ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) := by rw [hsq, mul_one]
          _ = ((-1 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ k) * (-1 : ZMod p) ^ k := by ring
          _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := by rw [← pow_add, Nat.sub_add_cancel hkm]
      rw [h4split, hsub_p, hneg_split]
      push_cast
      calc (4 : ZMod p) ^ (m - k) * (4 : ZMod p) ^ k *
            ((h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k *
              ((-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * ((m + k).choose (2 * k) : ZMod p)))
          = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * (4 : ZMod p) ^ (m - k) *
              ((h.choose k : ZMod p) ^ 2 * (4 : ZMod p) ^ k * (4 : ZMod p) ^ k) *
              ((m + k).choose (2 * k) : ZMod p) := by ring
        _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k * (4 : ZMod p) ^ (m - k) *
              ((2 * k).choose k : ZMod p) ^ 2 * ((m + k).choose (2 * k) : ZMod p) := by
              rw [hhalf_sq]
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
    -- Apply clausen_legendre_int m evaluated at 0!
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
      rw [intLegendre_eval_zero_even r]
      push_cast
      have hneg1 : (-1 : ZMod p) ^ (2 * r) = 1 := by rw [pow_mul]; norm_num
      have hneg2 : ((-1 : ZMod p) ^ r) ^ 2 = 1 := by rw [← pow_mul, mul_comm]; norm_num
      rw [hneg1, one_mul, mul_pow, hneg2, one_mul]
      have hhalf := choose_half_mul_four_pow_mod_p p hp2 r hrle
      have hsq := congrArg (fun x : ZMod p => x ^ 2) hhalf
      rw [mul_pow, mul_pow, hneg2, one_mul, ← pow_mul, mul_comm r 2] at hsq
      change ((2 * r).choose r : ZMod p) ^ 2 = (4 : ZMod p) ^ (2 * r) * ((p / 2).choose r : ZMod p) ^ 2
      linear_combination -hsq
    · subst hr
      have hcond : ¬ ((2 * r + 1) % 2 = 0 ∧ (2 * r + 1) / 2 ≤ h) := by omega
      simp only [hcond, ↓reduceIte, mul_zero, intLegendre_eval_zero_odd r, Int.cast_zero,
        zero_pow (show 2 ≠ 0 by decide)]
  -- Extend from m ≤ h to all m via palindromy!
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
        refine Finset.sum_congr rfl ?_
        intro k hk
        have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        by_cases hk1 : k ≤ 2 * h - m
        · have hk2 : k ≤ m := by omega
          simp only [hk1, hk2, ↓reduceIte]
          have hsym := Nat.choose_symm (n := 2 * h - 2 * k) (k := m - k) (by omega)
          have hsub : 2 * h - 2 * k - (m - k) = 2 * h - m - k := by omega
          rw [hsub] at hsym
          rw [hsym]
        · simp only [hk1, ↓reduceIte]
          by_cases hk2 : k ≤ m
          · simp only [hk2, ↓reduceIte]
            have hlt : 2 * h - 2 * k < m - k := by omega
            rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
          · simp [hk2]
      rw [hl_pal, hle_h (2 * h - m) hmir_le]
      by_cases hpar : m % 2 = 0
      · have hc1 : m % 2 = 0 ∧ m / 2 ≤ h := ⟨hpar, by omega⟩
        have hc2 : (2 * h - m) % 2 = 0 ∧ (2 * h - m) / 2 ≤ h := ⟨by omega, by omega⟩
        simp only [hc1, hc2, and_self, ↓reduceIte]
        have hsym : (2 * h - m) / 2 = h - m / 2 := by omega
        rw [hsym, Nat.choose_symm (by omega)]
      · have hc1 : ¬ (m % 2 = 0 ∧ m / 2 ≤ h) := by omega
        have hc2 : ¬ ((2 * h - m) % 2 = 0 ∧ (2 * h - m) / 2 ≤ h) := by omega
        simp [hc1, hc2]
    · have hc : ¬ (m % 2 = 0 ∧ m / 2 ≤ h) := by omega
      simp only [hc, ↓reduceIte]
      apply Finset.sum_eq_zero
      intro k hk
      have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      by_cases hkm : k ≤ m
      · simp only [hkm, ↓reduceIte]
        have hlt : 2 * h - 2 * k < m - k := by omega
        rw [Nat.choose_eq_zero_of_lt hlt, Nat.cast_zero, mul_zero]
      · simp [hkm]

private lemma eval₂_toQuad_pow_p (p : ℕ) [Fact p.Prime] (P : Polynomial (ZMod p))
    (x : QuadNeg7 (ZMod p)) :
    P.eval₂ (QuadNeg7.toQuad (ZMod p)) (x ^ p) = (P.eval₂ (QuadNeg7.toQuad (ZMod p)) x) ^ p := by
  have : CharP (QuadNeg7 (ZMod p)) p := QuadNeg7.charP_quadNeg7 p
  induction P using Polynomial.induction_on' with
  | add P Q ihP ihQ =>
    simp only [eval₂_add, ihP, ihQ, add_pow_char]
  | monomial n c =>
    simp only [eval₂_monomial, mul_pow, ← pow_mul, mul_comm p n]
    congr 1
    rw [← map_pow, ZMod.pow_card]

/-- Vanishing of the Legendre polynomial at $3\sqrt{-7}$ modulo every inert prime $p$ with
$(p/7) = -1$. -/
private lemma intLegendre_eval_3s_eq_zero_mod_p (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7)
    (hleg : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    QuadNeg7.map (Int.castRingHom (ZMod p))
      ((intLegendre (p / 2)).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩) = 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp2, hneg7_leg⟩ := legendre_neg_seven_eq_neg_one p hp7 hleg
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
    have hdvd := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
  set inv2 : ZMod p := (2 : ZMod p)⁻¹
  have h2inv : (2 : ZMod p) * inv2 = 1 := mul_inv_cancel₀ h2ne
  let s : QuadNeg7 (ZMod p) := ⟨0, 1⟩
  let u : QuadNeg7 (ZMod p) := ⟨3 * inv2 ^ 3, inv2 ^ 3⟩
  let lam : QuadNeg7 (ZMod p) := ⟨31 * inv2 ^ 5, 3 * inv2 ^ 5⟩
  let z0 : QuadNeg7 (ZMod p) := QuadNeg7.map (Int.castRingHom (ZMod p))
    ((intLegendre h).eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩)
  have h2K_inv : (2 : QuadNeg7 (ZMod p)) * QuadNeg7.toQuad (ZMod p) inv2 = 1 := by
    rw [← QuadNeg7.toQuad_ofNat, ← map_mul, h2inv, map_one]
  have hcancel2K : ∀ (k : ℕ) {a b : QuadNeg7 (ZMod p)},
      (2 : QuadNeg7 (ZMod p)) ^ k * a = (2 : QuadNeg7 (ZMod p)) ^ k * b → a = b := by
    intro k a b hab
    have hinv : (QuadNeg7.toQuad (ZMod p) inv2) ^ k * (2 : QuadNeg7 (ZMod p)) ^ k = 1 := by
      rw [← mul_pow, mul_comm, h2K_inv, one_pow]
    calc a = 1 * a := (one_mul a).symm
      _ = ((QuadNeg7.toQuad (ZMod p) inv2) ^ k * (2 : QuadNeg7 (ZMod p)) ^ k) * a := by rw [hinv]
      _ = (QuadNeg7.toQuad (ZMod p) inv2) ^ k * ((2 : QuadNeg7 (ZMod p)) ^ k * a) := by ring
      _ = (QuadNeg7.toQuad (ZMod p) inv2) ^ k * ((2 : QuadNeg7 (ZMod p)) ^ k * b) := by rw [hab]
      _ = ((QuadNeg7.toQuad (ZMod p) inv2) ^ k * (2 : QuadNeg7 (ZMod p)) ^ k) * b := by ring
      _ = 1 * b := by rw [hinv]
      _ = b := one_mul b
  have h2pow : ∀ k : ℕ, (2 : QuadNeg7 (ZMod p)) ^ k = ⟨(2 : ZMod p) ^ k, 0⟩ := by
    intro k
    rw [← QuadNeg7.toQuad_ofNat, ← map_pow]
    rfl
  have h8u : (2 : QuadNeg7 (ZMod p)) ^ 3 * u = ⟨3, 1⟩ := by
    have h23 : (2 : ZMod p) ^ 3 * inv2 ^ 3 = 1 := by rw [← mul_pow, h2inv, one_pow]
    rw [h2pow 3]
    ext
    · simp only [QuadNeg7.mul_re, mul_zero, zero_mul, sub_zero, u]
      linear_combination 3 * h23
    · simp only [QuadNeg7.mul_im, zero_mul, add_zero, u]
      exact h23
  have h32lam : (2 : QuadNeg7 (ZMod p)) ^ 5 * lam = ⟨31, 3⟩ := by
    have h25 : (2 : ZMod p) ^ 5 * inv2 ^ 5 = 1 := by rw [← mul_pow, h2inv, one_pow]
    rw [h2pow 5]
    ext
    · simp only [QuadNeg7.mul_re, mul_zero, zero_mul, sub_zero, lam]
      linear_combination 31 * h25
    · simp only [QuadNeg7.mul_im, zero_mul, add_zero, lam]
      linear_combination 3 * h25
  have h3s_eq : (3 : QuadNeg7 (ZMod p)) * s = ⟨0, 3⟩ := by
    rw [← QuadNeg7.toQuad_ofNat]
    ext <;> simp [s]
  -- Express z0 directly as eval₂ in QuadNeg7 (ZMod p)
  have hz0_eq : z0 = ∑ k ∈ Finset.range (h + 1),
      QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) *
        (3 * s - 1) ^ k * (3 * s + 1) ^ (h - k) := by
    simp only [z0, intLegendre, eval₂_finsetSum, map_sum]
    refine Finset.sum_congr rfl ?_
    intro k _
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_sub, eval₂_add, eval₂_X, eval₂_one,
      map_mul, map_pow, map_sub, map_add, map_one]
    have h3s : QuadNeg7.map (Int.castRingHom (ZMod p)) ⟨0, 3⟩ = 3 * s := by
      rw [h3s_eq]; ext <;> simp
    have hto : QuadNeg7.map (Int.castRingHom (ZMod p)) (QuadNeg7.toQuad ℤ (h.choose k : ℤ)) =
        QuadNeg7.toQuad (ZMod p) (h.choose k : ZMod p) := by
      ext <;> simp
    rw [h3s, hto]
  -- Core algebraic identities in QuadNeg7 (ZMod p) via clearing powers of 2
  have h1u_lam : (1 + u) ^ 2 * lam = 4 * u := by
    apply hcancel2K 11
    have hL : (2 : QuadNeg7 (ZMod p)) ^ 11 * ((1 + u) ^ 2 * lam) =
        ((2 : QuadNeg7 (ZMod p)) ^ 3 + (2 : QuadNeg7 (ZMod p)) ^ 3 * u) ^ 2 *
          ((2 : QuadNeg7 (ZMod p)) ^ 5 * lam) := by ring
    have hR : (2 : QuadNeg7 (ZMod p)) ^ 11 * (4 * u) =
        (2 : QuadNeg7 (ZMod p)) ^ 10 * ((2 : QuadNeg7 (ZMod p)) ^ 3 * u) := by ring
    rw [hL, hR, h8u, h32lam]
    have h23 : (2 : QuadNeg7 (ZMod p)) ^ 3 = ⟨8, 0⟩ := by
      rw [h2pow 3]; ext <;> norm_num
    have h210 : (2 : QuadNeg7 (ZMod p)) ^ 10 = ⟨1024, 0⟩ := by
      rw [h2pow 10]; ext <;> norm_num
    rw [h23, h210]
    ext <;> simp [sq] <;> ring
  have h1u_onelam : (1 + u) ^ 2 * (1 - lam) = (1 - u) ^ 2 := by
    linear_combination -h1u_lam
  have h3s_lam : (3 * s + 1) * lam = 3 * s - 1 := by
    apply hcancel2K 5
    have hL : (2 : QuadNeg7 (ZMod p)) ^ 5 * ((3 * s + 1) * lam) =
        (3 * s + 1) * ((2 : QuadNeg7 (ZMod p)) ^ 5 * lam) := by ring
    rw [hL, h32lam, h3s_eq]
    have h25 : (2 : QuadNeg7 (ZMod p)) ^ 5 = ⟨32, 0⟩ := by
      rw [h2pow 5]; ext <;> norm_num
    rw [h25]
    ext <;> simp <;> ring
  have h3s_onelam : (3 * s + 1) * (1 - lam) = 2 := by
    linear_combination -h3s_lam
  have hu2_eq : u ^ 2 = (1 - lam) ^ p := by
    rw [QuadNeg7.frobenius_eq_conj p hp2 hneg7_pow]
    apply hcancel2K 6
    have hL : (2 : QuadNeg7 (ZMod p)) ^ 6 * u ^ 2 = ((2 : QuadNeg7 (ZMod p)) ^ 3 * u) ^ 2 := by ring
    have h26 : (2 : QuadNeg7 (ZMod p)) ^ 6 = ⟨64, 0⟩ := by
      rw [h2pow 6]; ext <;> norm_num
    have hR : (2 : QuadNeg7 (ZMod p)) ^ 6 * (⟨(1 - lam).re, -(1 - lam).im⟩ : QuadNeg7 (ZMod p)) =
        ⟨2, 0⟩ * ⟨(2 : ZMod p) ^ 5 * (1 - lam).re, -((2 : ZMod p) ^ 5 * (1 - lam).im)⟩ := by
      rw [h26]; ext <;> simp <;> ring
    have h32_1lam : (2 : QuadNeg7 (ZMod p)) ^ 5 * (1 - lam) = ⟨1, -3⟩ := by
      have h25 : (2 : QuadNeg7 (ZMod p)) ^ 5 = ⟨32, 0⟩ := by
        rw [h2pow 5]; ext <;> norm_num
      have h1 : (2 : QuadNeg7 (ZMod p)) ^ 5 * (1 - lam) = (2 : QuadNeg7 (ZMod p)) ^ 5 - (2 : QuadNeg7 (ZMod p)) ^ 5 * lam := by ring
      rw [h1, h32lam, h25]
      ext
      · simp; norm_num
      · simp
    have hre32 : (2 : ZMod p) ^ 5 * (1 - lam).re = 1 := by
      have := congrArg QuadNeg7.re h32_1lam
      rw [h2pow 5] at this
      simp only [QuadNeg7.mul_re, mul_zero, zero_mul, sub_zero] at this
      exact this
    have him32 : (2 : ZMod p) ^ 5 * (1 - lam).im = -3 := by
      have := congrArg QuadNeg7.im h32_1lam
      rw [h2pow 5] at this
      simp only [QuadNeg7.mul_im, zero_mul, add_zero] at this
      exact this
    rw [hL, h8u, hR, hre32, him32]
    ext <;> simp [sq] <;> ring
  -- Link z0 with H_h(lam)
  let Hlam : QuadNeg7 (ZMod p) := (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) lam
  have hz0_Hlam : z0 = (3 * s + 1) ^ h * Hlam := by
    rw [hz0_eq]
    dsimp only [Hlam]
    unfold hassePoly
    rw [eval₂_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X]
    have hsplit : (3 * s + 1) ^ h = (3 * s + 1) ^ k * (3 * s + 1) ^ (h - k) := by
      rw [← pow_add, Nat.add_sub_cancel' hkh]
    rw [hsplit]
    calc QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * (3 * s - 1) ^ k * (3 * s + 1) ^ (h - k)
        = QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * ((3 * s + 1) * lam) ^ k *
            (3 * s + 1) ^ (h - k) := by rw [h3s_lam]
      _ = (3 * s + 1) ^ k * (3 * s + 1) ^ (h - k) *
            (QuadNeg7.toQuad (ZMod p) ((h.choose k : ZMod p) ^ 2) * lam ^ k) := by
            rw [mul_pow]; ring
  have h2_Hlam : (2 : QuadNeg7 (ZMod p)) ^ h * Hlam = (1 - lam) ^ h * z0 := by
    rw [hz0_Hlam, ← mul_assoc, ← mul_pow, mul_comm (1 - lam), h3s_onelam]
  -- Evaluate Landen identity at u in QuadNeg7 (ZMod p)
  have hlanden_u : (1 + u) ^ (2 * h) * Hlam = (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) (u ^ 2) := by
    have he := congrArg (fun P : Polynomial (ZMod p) => P.eval₂ (QuadNeg7.toQuad (ZMod p)) u)
      (hassePoly_landen p hp2)
    rw [eval₂_finsetSum, eval₂_comp] at he
    have hrhs_eq : (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) ((X ^ 2).eval₂ (QuadNeg7.toQuad (ZMod p)) u) =
        (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) (u ^ 2) := by
      simp [eval₂_pow, eval₂_X]
    rw [hrhs_eq] at he
    rw [← he]
    dsimp only [Hlam]
    unfold hassePoly
    rw [eval₂_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl ?_
    intro k hk
    have hkh : k ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    simp only [eval₂_mul, eval₂_C, eval₂_pow, eval₂_X, eval₂_add, eval₂_one, map_mul, map_pow]
    have h4_eq : QuadNeg7.toQuad (ZMod p) (4 : ZMod p) = (4 : QuadNeg7 (ZMod p)) :=
      QuadNeg7.toQuad_ofNat 4
    rw [h4_eq]
    have hpow_split : (1 + u) ^ (2 * h) = ((1 + u) ^ 2) ^ k * (1 + u) ^ (2 * h - 2 * k) := by
      rw [← pow_mul, ← pow_add, show 2 * k + (2 * h - 2 * k) = 2 * h by omega]
    rw [hpow_split]
    calc ((1 + u) ^ 2) ^ k * (1 + u) ^ (2 * h - 2 * k) *
          (QuadNeg7.toQuad (ZMod p) (h.choose k : ZMod p) ^ 2 * lam ^ k)
        = QuadNeg7.toQuad (ZMod p) (h.choose k : ZMod p) ^ 2 *
            (((1 + u) ^ 2 * lam) ^ k) * (1 + u) ^ (2 * h - 2 * k) := by rw [mul_pow]; ring
      _ = QuadNeg7.toQuad (ZMod p) (h.choose k : ZMod p) ^ 2 * (4 * u) ^ k *
            (1 + u) ^ (2 * h - 2 * k) := by rw [h1u_lam]
      _ = QuadNeg7.toQuad (ZMod p) (h.choose k : ZMod p) ^ 2 * (4 : QuadNeg7 (ZMod p)) ^ k * u ^ k *
            (1 + u) ^ (2 * h - 2 * k) := by rw [mul_pow]; ring
  -- Evaluate H_h(u^2) = H_h((1-lam)^p) = (H_h(1-lam))^p = (-1)^h * Hlam^p
  have hH_u2 : (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) (u ^ 2) =
      (-1 : QuadNeg7 (ZMod p)) ^ h * Hlam ^ p := by
    rw [hu2_eq, eval₂_toQuad_pow_p]
    have h1sub : (hassePoly p).eval₂ (QuadNeg7.toQuad (ZMod p)) (1 - lam) =
        (-1 : QuadNeg7 (ZMod p)) ^ h * Hlam := by
      have h1 := hassePoly_one_sub p hp2
      rw [← C_mul'] at h1
      have he := congrArg (fun P : Polynomial (ZMod p) => P.eval₂ (QuadNeg7.toQuad (ZMod p)) lam) h1
      rw [eval₂_comp, eval₂_mul, eval₂_C] at he
      have harg : (1 - X : Polynomial (ZMod p)).eval₂ (QuadNeg7.toQuad (ZMod p)) lam = 1 - lam := by
        simp
      have hneg_to : QuadNeg7.toQuad (ZMod p) ((-1 : ZMod p) ^ h) = (-1 : QuadNeg7 (ZMod p)) ^ h := by
        rw [map_pow]; ext <;> simp
      rw [harg, hneg_to] at he
      exact he
    rw [h1sub, mul_pow]
    have hneg_p : ((-1 : QuadNeg7 (ZMod p)) ^ h) ^ p = (-1 : QuadNeg7 (ZMod p)) ^ h := by
      rw [← pow_mul, mul_comm, pow_mul, hp.odd_of_ne_two hp2 |>.neg_one_pow]
    rw [hneg_p]
  -- Evaluate z0^p = (-1)^h * z0
  have hz0_pow : z0 ^ p = (-1 : QuadNeg7 (ZMod p)) ^ h * z0 := by
    have h3s_p : (3 * s) ^ p = -(3 * s) := by
      rw [QuadNeg7.frobenius_eq_conj p hp2 hneg7_pow, h3s_eq]
      ext <;> simp
    have hmap_eval : ∀ P : Polynomial ℤ,
        QuadNeg7.map (Int.castRingHom (ZMod p)) (P.eval₂ (QuadNeg7.toQuad ℤ) ⟨0, 3⟩) =
        (P.map (Int.castRingHom (ZMod p))).eval₂ (QuadNeg7.toQuad (ZMod p)) (3 * s) := by
      intro P
      induction P using Polynomial.induction_on' with
      | add P Q ihP ihQ => simp [eval₂_add, ihP, ihQ]
      | monomial n c =>
        simp only [eval₂_monomial, Polynomial.map_monomial, map_mul, map_pow]
        have h3s : QuadNeg7.map (Int.castRingHom (ZMod p)) ⟨0, 3⟩ = 3 * s := by
          rw [h3s_eq]; ext <;> simp
        have hto : QuadNeg7.map (Int.castRingHom (ZMod p)) (QuadNeg7.toQuad ℤ c) =
            QuadNeg7.toQuad (ZMod p) (Int.castRingHom (ZMod p) c) := by ext <;> simp
        rw [h3s, hto]
    have hz0_p2 : z0 ^ p =
        ((intLegendre h).map (Int.castRingHom (ZMod p))).eval₂ (QuadNeg7.toQuad (ZMod p)) (-(3 * s)) := by
      rw [← h3s_p, eval₂_toQuad_pow_p, ← hmap_eval]
    have hneg_map : ((intLegendre h).map (Int.castRingHom (ZMod p))).comp (-X) =
        C ((-1 : ZMod p) ^ h) * (intLegendre h).map (Int.castRingHom (ZMod p)) := by
      have h := congrArg (Polynomial.map (Int.castRingHom (ZMod p))) (intLegendre_comp_neg h)
      rw [map_comp, ← C_mul', Polynomial.map_mul, map_C] at h
      simpa using h
    have he := congrArg (fun P : Polynomial (ZMod p) => P.eval₂ (QuadNeg7.toQuad (ZMod p)) (3 * s)) hneg_map
    rw [eval₂_comp, eval₂_mul, eval₂_C] at he
    have harg : (-X : Polynomial (ZMod p)).eval₂ (QuadNeg7.toQuad (ZMod p)) (3 * s) = -(3 * s) := by
      simp
    have hneg_to : QuadNeg7.toQuad (ZMod p) ((-1 : ZMod p) ^ h) = (-1 : QuadNeg7 (ZMod p)) ^ h := by
      rw [map_pow]; ext <;> simp
    rw [harg, hneg_to, ← hmap_eval] at he
    rw [hz0_p2, he]
  -- Combine 2^h * LHS = (1 - u)^(2h) * z0 and 2^h * RHS = u^(2h) * z0
  have h2_pow_p : ((2 : QuadNeg7 (ZMod p)) ^ h) ^ p = (2 : QuadNeg7 (ZMod p)) ^ h := by
    rw [← pow_mul, mul_comm, pow_mul]
    have h2p : (2 : QuadNeg7 (ZMod p)) ^ p = 2 := by
      rw [← QuadNeg7.toQuad_ofNat, ← map_pow, ZMod.pow_card]
    rw [h2p]
  have hLHS : (2 : QuadNeg7 (ZMod p)) ^ h * ((1 + u) ^ (2 * h) * Hlam) = (1 - u) ^ (2 * h) * z0 := by
    calc (2 : QuadNeg7 (ZMod p)) ^ h * ((1 + u) ^ (2 * h) * Hlam)
        = (1 + u) ^ (2 * h) * ((2 : QuadNeg7 (ZMod p)) ^ h * Hlam) := by ring
      _ = (1 + u) ^ (2 * h) * ((1 - lam) ^ h * z0) := by rw [h2_Hlam]
      _ = (((1 + u) ^ 2 * (1 - lam)) ^ h) * z0 := by rw [mul_pow, ← pow_mul]; ring
      _ = ((1 - u) ^ 2) ^ h * z0 := by rw [h1u_onelam]
      _ = (1 - u) ^ (2 * h) * z0 := by rw [← pow_mul]
  have hRHS : (2 : QuadNeg7 (ZMod p)) ^ h * ((-1 : QuadNeg7 (ZMod p)) ^ h * Hlam ^ p) =
      u ^ (2 * h) * z0 := by
    have hpow_2H := congrArg (fun x : QuadNeg7 (ZMod p) => x ^ p) h2_Hlam
    rw [mul_pow, mul_pow, h2_pow_p, hz0_pow] at hpow_2H
    have h1lam_hp : ((1 - lam) ^ h) ^ p = u ^ (2 * h) := by
      rw [← pow_mul, mul_comm h p, pow_mul, ← hu2_eq, ← pow_mul]
    rw [h1lam_hp] at hpow_2H
    have hneg_sq : (-1 : QuadNeg7 (ZMod p)) ^ h * (-1 : QuadNeg7 (ZMod p)) ^ h = 1 := by
      rw [← mul_pow]; norm_num
    calc (2 : QuadNeg7 (ZMod p)) ^ h * ((-1 : QuadNeg7 (ZMod p)) ^ h * Hlam ^ p)
        = (-1 : QuadNeg7 (ZMod p)) ^ h * ((2 : QuadNeg7 (ZMod p)) ^ h * Hlam ^ p) := by ring
      _ = (-1 : QuadNeg7 (ZMod p)) ^ h * (u ^ (2 * h) * ((-1 : QuadNeg7 (ZMod p)) ^ h * z0)) := by
            rw [hpow_2H]
      _ = ((-1 : QuadNeg7 (ZMod p)) ^ h * (-1 : QuadNeg7 (ZMod p)) ^ h) * (u ^ (2 * h) * z0) := by
            ring
      _ = u ^ (2 * h) * z0 := by rw [hneg_sq, one_mul]
  have hmain_eq : ((1 - u) ^ (2 * h) - u ^ (2 * h)) * z0 = 0 := by
    have h1 : (2 : QuadNeg7 (ZMod p)) ^ h * ((1 + u) ^ (2 * h) * Hlam) =
        (2 : QuadNeg7 (ZMod p)) ^ h * ((-1 : QuadNeg7 (ZMod p)) ^ h * Hlam ^ p) := by
      rw [hlanden_u, hH_u2]
    rw [hLHS, hRHS] at h1
    linear_combination h1
  rcases QuadNeg7.mul_eq_zero_of_not_isSquare p hneg7_nsq hmain_eq with hdiff0 | hz0
  · exfalso
    have hpow_eq : (1 - u) ^ (2 * h) = u ^ (2 * h) := sub_eq_zero.mp hdiff0
    let w : QuadNeg7 (ZMod p) := ⟨inv2, -inv2⟩
    have h2w : (2 : QuadNeg7 (ZMod p)) * w = ⟨1, -1⟩ := by
      rw [← QuadNeg7.toQuad_ofNat]
      ext
      · simp only [QuadNeg7.mul_re, QuadNeg7.toQuad_re, QuadNeg7.toQuad_im, mul_zero, zero_mul, sub_zero, w]
        exact h2inv
      · simp only [QuadNeg7.mul_im, QuadNeg7.toQuad_re, QuadNeg7.toQuad_im, zero_mul, add_zero, w]
        linear_combination -h2inv
    have hwu : w * u = 1 - u := by
      apply hcancel2K 4
      have hL : (2 : QuadNeg7 (ZMod p)) ^ 4 * (w * u) =
          ((2 : QuadNeg7 (ZMod p)) * w) * ((2 : QuadNeg7 (ZMod p)) ^ 3 * u) := by ring
      have hR : (2 : QuadNeg7 (ZMod p)) ^ 4 * (1 - u) =
          (2 : QuadNeg7 (ZMod p)) ^ 4 - (2 : QuadNeg7 (ZMod p)) * ((2 : QuadNeg7 (ZMod p)) ^ 3 * u) := by ring
      have h24 : (2 : QuadNeg7 (ZMod p)) ^ 4 = ⟨16, 0⟩ := by
        rw [h2pow 4]; ext <;> norm_num
      have h21 : (2 : QuadNeg7 (ZMod p)) = ⟨2, 0⟩ := (QuadNeg7.toQuad_ofNat 2).symm
      rw [hL, hR, h2w, h8u, h24, h21]
      ext <;> simp <;> ring
    have hu_ne : u ≠ 0 := by
      intro hu0
      have him := congrArg QuadNeg7.im hu0
      simp only [u, QuadNeg7.zero_im] at him
      exact pow_ne_zero 3 (inv_ne_zero h2ne) him
    have hu_pow_ne : u ^ (2 * h) ≠ 0 := by
      intro h0
      have : ∀ n : ℕ, u ^ n ≠ 0 := by
        intro n; induction n with
        | zero =>
          intro h1
          have := congrArg QuadNeg7.re h1
          simp at this
        | succ n ihn =>
          intro h1
          rw [pow_succ] at h1
          rcases QuadNeg7.mul_eq_zero_of_not_isSquare p hneg7_nsq h1 with h | h
          · exact ihn h
          · exact hu_ne h
      exact this (2 * h) h0
    have hw_2h : w ^ (2 * h) = 1 := by
      have hmul : (w ^ (2 * h) - 1) * u ^ (2 * h) = 0 := by
        calc (w ^ (2 * h) - 1) * u ^ (2 * h)
            = (w * u) ^ (2 * h) - u ^ (2 * h) := by rw [mul_pow]; ring
          _ = (1 - u) ^ (2 * h) - u ^ (2 * h) := by rw [hwu]
          _ = 0 := by rw [hpow_eq, sub_self]
      rcases QuadNeg7.mul_eq_zero_of_not_isSquare p hneg7_nsq hmul with h | h
      · exact sub_eq_zero.mp h
      · exact absurd h hu_pow_ne
    have hwp : w ^ p = w := by
      have hstep : w ^ p = w ^ (2 * h + 1) := congrArg (w ^ ·) h2h.symm
      rw [hstep, pow_succ, hw_2h, one_mul]
    rw [QuadNeg7.frobenius_eq_conj p hp2 hneg7_pow] at hwp
    have him := congrArg QuadNeg7.im hwp
    simp only [w, neg_neg] at him
    have h2inv0 : (2 : ZMod p) * inv2 = 0 := by linear_combination him
    rw [h2inv] at h2inv0
    exact one_ne_zero h2inv0
  · exact hz0

/-- **Main Theorem (OEIS A179537, Conjecture 2):**
For every prime $p \neq 7$ with $\left(\frac{p}{7}\right) = -1$,
$$
  \sum_{k=0}^{p-1} (-1)^k \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j
  \equiv 0 \pmod{p^2}.
$$ -/
theorem sum_alt_a_modEq_zero (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7)
    (hleg : letI : Fact (Nat.Prime 7) := ⟨by decide⟩; legendreSym 7 p = -1) :
    (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  obtain ⟨hp2, _⟩ := legendre_neg_seven_eq_neg_one p hp7 hleg
  set h := p / 2
  have h4_coprime : IsCoprime ((4 : ℤ) ^ h) ((p : ℤ) ^ 2) := by
    have hc : Nat.Coprime (4 ^ h) (p ^ 2) := by
      refine Nat.Coprime.pow_right 2 (Nat.Coprime.pow_left h ?_)
      have h2c : Nat.Coprime 2 p :=
        (hp.coprime_iff_not_dvd.mpr (fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h))).symm
      simpa [show (4 : ℕ) = 2 * 2 by decide] using h2c.mul_left h2c
    exact_mod_cast hc.isCoprime
  apply modEq_cancel_left_of_coprime h4_coprime
  rw [mul_zero]
  have hstep1 := (sum_alt_a_modEq_sum_central_cube p hp2).mul_left ((4 : ℤ) ^ h)
  have hstep2 :
      (4 : ℤ) ^ h * ∑ j ∈ Finset.range (h + 1), ((2 * j).choose j : ℤ) ^ 3 ≡
      (4 : ℤ) ^ h * ∑ j ∈ Finset.range (h + 1),
        (h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (-16 : ℤ) ^ j [ZMOD (p : ℤ) ^ 2] := by
    refine Int.ModEq.mul_left ((4 : ℤ) ^ h) ?_
    refine modEq_sum (Finset.range (h + 1)) _ _ _ ?_
    intro j hj
    have hjh : j ≤ h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
    have hcb := (central_choose_sq_modEq_half p hp2 j hjh).mul_right ((2 * j).choose j : ℤ)
    have hL : ((2 * j).choose j : ℤ) ^ 2 * ((2 * j).choose j : ℤ) = ((2 * j).choose j : ℤ) ^ 3 := by ring
    have hR : (-16 : ℤ) ^ j * (h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) =
        (h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (-16 : ℤ) ^ j := by ring
    rw [hL, hR] at hcb
    exact hcb
  have hstep3 :
      (4 : ℤ) ^ h * ∑ j ∈ Finset.range (h + 1),
        (h.choose j : ℤ) * ((h + j).choose j : ℤ) * ((2 * j).choose j : ℤ) * (-16 : ℤ) ^ j ≡
      0 [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_zero_iff_dvd, ← clausen_eval_3s h]
    exact QuadNeg7.sq_re_dvd_of_map_eq_zero _ p (intLegendre_eval_3s_eq_zero_mod_p p hp7 hleg)
  exact hstep1.trans (hstep2.trans hstep3)

/-! ### Part 4: Weighted supercongruence for $\sum_{k=0}^{p-1} (42k+37)(-1)^k a(k) \pmod{p^2}$ -/

private lemma add_choose_eq_sum_range (a b n : ℕ) :
    (a + b).choose n = ∑ k ∈ Finset.range (n + 1), a.choose k * b.choose (n - k) := by
  rw [Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => a.choose i * b.choose j)]

private lemma double_vandermonde_choose (j n : ℕ) :
    (2 * j).choose j * (2 * j + n).choose (2 * j) =
      ∑ r ∈ Finset.range (j + 1),
        (2 * j).choose (j - r) * n.choose r * (2 * j + n + r).choose (2 * j + n) := by
  have hexpand : ∀ r ∈ Finset.range (j + 1),
      (2 * j).choose (j - r) * n.choose r * (2 * j + n + r).choose (2 * j + n) =
        ∑ a ∈ Finset.range (j + 1),
          (2 * j).choose (j - r) * n.choose r * ((2 * j + n).choose a * r.choose a) := by
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [Nat.choose_symm_add, add_choose_eq_sum_range]
    have hsym : ∀ a ∈ Finset.range (r + 1),
        (2 * j + n).choose a * r.choose (r - a) = (2 * j + n).choose a * r.choose a := by
      intro a ha
      rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))]
    rw [Finset.sum_congr rfl hsym]
    have hsub : Finset.range (r + 1) ⊆ Finset.range (j + 1) := Finset.range_mono (by omega)
    have hpad : ∑ a ∈ Finset.range (r + 1), (2 * j + n).choose a * r.choose a =
        ∑ a ∈ Finset.range (j + 1), (2 * j + n).choose a * r.choose a := by
      refine Finset.sum_subset hsub ?_
      intro a _ ha
      simp only [Finset.mem_range] at ha
      rw [Nat.choose_eq_zero_of_lt (show r < a by omega), mul_zero]
    rw [hpad, Finset.mul_sum]
  rw [Finset.sum_congr rfl hexpand, Finset.sum_comm]
  have hinner : ∀ a ∈ Finset.range (j + 1),
      ∑ r ∈ Finset.range (j + 1),
        (2 * j).choose (j - r) * n.choose r * ((2 * j + n).choose a * r.choose a) =
      (2 * j + n).choose j * (n.choose a * j.choose (j - a)) := by
    intro a ha
    have haj : a ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hsplit : j + 1 = a + (j - a + 1) := by omega
    rw [hsplit, Finset.sum_range_add]
    have hzero : ∑ r ∈ Finset.range a,
        (2 * j).choose (j - r) * n.choose r * ((2 * j + n).choose a * r.choose a) = 0 := by
      apply Finset.sum_eq_zero
      intro r hr
      rw [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hr)]
      ring
    rw [hzero, zero_add]
    have hshift : ∑ s ∈ Finset.range (j - a + 1),
        (2 * j).choose (j - (a + s)) * n.choose (a + s) *
          ((2 * j + n).choose a * (a + s).choose a) =
        (2 * j + n).choose a * n.choose a *
          ∑ s ∈ Finset.range (j - a + 1), (n - a).choose s * (2 * j).choose (j - a - s) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro s _
      have hmul : n.choose (a + s) * (a + s).choose a = n.choose a * (n - a).choose (a + s - a) :=
        Nat.choose_mul (Nat.le_add_right a s)
      have hsub1 : a + s - a = s := by omega
      have hsub2 : j - (a + s) = j - a - s := by omega
      rw [hsub1] at hmul
      rw [hsub2]
      calc (2 * j).choose (j - a - s) * n.choose (a + s) *
              ((2 * j + n).choose a * (a + s).choose a)
          = (2 * j + n).choose a * (n.choose (a + s) * (a + s).choose a) *
              (2 * j).choose (j - a - s) := by ring
        _ = (2 * j + n).choose a * (n.choose a * (n - a).choose s) *
              (2 * j).choose (j - a - s) := by rw [hmul]
        _ = (2 * j + n).choose a * n.choose a *
              ((n - a).choose s * (2 * j).choose (j - a - s)) := by ring
    rw [hshift, ← add_choose_eq_sum_range (n - a) (2 * j) (j - a), Nat.choose_symm haj]
    by_cases han : a ≤ n
    · have heq : n - a + 2 * j = 2 * j + n - a := by omega
      rw [heq]
      have hcomb : (2 * j + n).choose j * j.choose a =
          (2 * j + n).choose a * (2 * j + n - a).choose (j - a) :=
        Nat.choose_mul haj
      calc (2 * j + n).choose a * n.choose a * (2 * j + n - a).choose (j - a)
          = ((2 * j + n).choose a * (2 * j + n - a).choose (j - a)) * n.choose a := by ring
        _ = ((2 * j + n).choose j * j.choose a) * n.choose a := by rw [← hcomb]
        _ = (2 * j + n).choose j * (n.choose a * j.choose a) := by ring
    · rw [Nat.choose_eq_zero_of_lt (show n < a by omega)]
      ring
  rw [Finset.sum_congr rfl hinner, ← Finset.mul_sum, ← add_choose_eq_sum_range n j j]
  have hfin : (2 * j + n).choose (2 * j) * (2 * j).choose j =
      (2 * j + n).choose j * (2 * j + n - j).choose (2 * j - j) :=
    Nat.choose_mul (show j ≤ 2 * j by omega)
  have hsub : 2 * j + n - j = n + j := by omega
  have hsub2 : 2 * j - j = j := by omega
  rw [hsub, hsub2] at hfin
  linarith

private lemma choose_sq_mul_central_eq_sum (j k : ℕ) :
    (2 * j).choose j * (k.choose (2 * j)) ^ 2 =
      ∑ r ∈ Finset.range (j + 1),
        (2 * j + 2 * r).choose r * (2 * j + r).choose j * j.choose r *
          (k + r).choose (2 * j + 2 * r) := by
  by_cases hk : k < 2 * j
  · rw [Nat.choose_eq_zero_of_lt hk]
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero]
    symm
    apply Finset.sum_eq_zero
    intro r _
    rw [Nat.choose_eq_zero_of_lt (show k + r < 2 * j + 2 * r by omega), mul_zero]
  · obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show 2 * j ≤ k by omega)
    have hdv := double_vandermonde_choose j n
    have hmul_lhs : (2 * j).choose j * ((2 * j + n).choose (2 * j)) ^ 2 =
        (2 * j + n).choose (2 * j) * ((2 * j).choose j * (2 * j + n).choose (2 * j)) := by ring
    rw [hmul_lhs, hdv, Finset.mul_sum]
    symm
    refine Finset.sum_congr rfl ?_
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    by_cases hrn : r ≤ n
    · set D := r.factorial * (2 * j + r).factorial * j.factorial * (j + r).factorial *
          r.factorial * (j - r).factorial * (2 * j + 2 * r).factorial * (n - r).factorial *
          (2 * j).factorial * n.factorial * (2 * j + n).factorial
      have hpos : 0 < D := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have f1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * j + 2 * r by omega)
      have f2 := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j + r by omega)
      have f3 := Nat.choose_mul_factorial_mul_factorial hrj
      have f4 := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 2 * r ≤ 2 * j + n + r by omega)
      have f5 := Nat.choose_mul_factorial_mul_factorial (show 2 * j ≤ 2 * j + n by omega)
      have f6 := Nat.choose_mul_factorial_mul_factorial (show j - r ≤ 2 * j by omega)
      have f7 := Nat.choose_mul_factorial_mul_factorial hrn
      have f8 := Nat.choose_mul_factorial_mul_factorial (show 2 * j + n ≤ 2 * j + n + r by omega)
      have s1 : 2 * j + 2 * r - r = 2 * j + r := by omega
      have s2 : 2 * j + r - j = j + r := by omega
      have s4 : 2 * j + n + r - (2 * j + 2 * r) = n - r := by omega
      have s5 : 2 * j + n - 2 * j = n := by omega
      have s6 : 2 * j - (j - r) = j + r := by omega
      have s8 : 2 * j + n + r - (2 * j + n) = r := by omega
      rw [s1] at f1; rw [s2] at f2; rw [s4] at f4; rw [s5] at f5; rw [s6] at f6; rw [s8] at f8
      calc (2 * j + 2 * r).choose r * (2 * j + r).choose j * j.choose r *
              (2 * j + n + r).choose (2 * j + 2 * r) * D
          = ((2 * j + 2 * r).choose r * r.factorial * (2 * j + r).factorial) *
            ((2 * j + r).choose j * j.factorial * (j + r).factorial) *
            (j.choose r * r.factorial * (j - r).factorial) *
            ((2 * j + n + r).choose (2 * j + 2 * r) * (2 * j + 2 * r).factorial * (n - r).factorial) *
            ((2 * j).factorial * n.factorial * (2 * j + n).factorial) := by dsimp [D]; ring
        _ = (2 * j + 2 * r).factorial * (2 * j + r).factorial * j.factorial *
            (2 * j + n + r).factorial * ((2 * j).factorial * n.factorial * (2 * j + n).factorial) := by
            rw [f1, f2, f3, f4]
        _ = ((2 * j + n).choose (2 * j) * (2 * j).factorial * n.factorial) *
            ((2 * j).choose (j - r) * (j - r).factorial * (j + r).factorial) *
            (n.choose r * r.factorial * (n - r).factorial) *
            ((2 * j + n + r).choose (2 * j + n) * (2 * j + n).factorial * r.factorial) *
            ((2 * j + 2 * r).factorial * (2 * j + r).factorial * j.factorial) := by
            rw [f5, f6, f7, f8]; ring
        _ = (2 * j + n).choose (2 * j) *
              ((2 * j).choose (j - r) * n.choose r * (2 * j + n + r).choose (2 * j + n)) * D := by
            dsimp [D]; ring
    · have h1 : n.choose r = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have h2 : (2 * j + n + r).choose (2 * j + 2 * r) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [h1, h2]
      ring

private lemma mul_choose_eq_choose_add_choose (j r k : ℕ) :
    (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * ((k + r).choose (2 * j + 2 * r) : ℤ) =
      (2 * (j : ℤ) + 2 * (r : ℤ) + 1) *
        (((k + r + 1).choose (2 * j + 2 * r + 1) : ℤ) +
          ((k + r).choose (2 * j + 2 * r + 1) : ℤ)) := by
  by_cases hkr : k + r < 2 * j + 2 * r
  · rw [Nat.choose_eq_zero_of_lt hkr,
      Nat.choose_eq_zero_of_lt (show k + r + 1 < 2 * j + 2 * r + 1 by omega),
      Nat.choose_eq_zero_of_lt (show k + r < 2 * j + 2 * r + 1 by omega)]
    simp
  · have hle : 2 * j + 2 * r ≤ k + r := by omega
    have h1 : (2 * j + 2 * r + 1) * (k + r + 1).choose (2 * j + 2 * r + 1) =
        (k + r + 1) * (k + r).choose (2 * j + 2 * r) :=
      mul_choose_succ (k + r) (2 * j + 2 * r)
    have h2 : (k + r).choose (2 * j + 2 * r + 1) * (2 * j + 2 * r + 1) =
        (k + r).choose (2 * j + 2 * r) * (k + r - (2 * j + 2 * r)) :=
      Nat.choose_succ_right_eq (k + r) (2 * j + 2 * r)
    have h1z : ((2 * j + 2 * r + 1 : ℕ) : ℤ) * ((k + r + 1).choose (2 * j + 2 * r + 1) : ℤ) =
        ((k + r + 1 : ℕ) : ℤ) * ((k + r).choose (2 * j + 2 * r) : ℤ) := by
      exact_mod_cast h1
    have h2z : ((k + r).choose (2 * j + 2 * r + 1) : ℤ) * ((2 * j + 2 * r + 1 : ℕ) : ℤ) =
        ((k + r).choose (2 * j + 2 * r) : ℤ) * ((k + r - (2 * j + 2 * r) : ℕ) : ℤ) := by
      exact_mod_cast h2
    rw [Nat.cast_sub hle] at h2z
    push_cast at h1z h2z
    linarith

private lemma choose_mul_succ_choose_eq_mul_choose_choose (p j r : ℕ) (hp : 1 ≤ p) :
    (2 * j + 2 * r + 1) * (2 * j + 2 * r).choose r * (p + r).choose (2 * j + 2 * r + 1) =
      p * (p + r).choose r * (p - 1).choose (2 * j + r) := by
  by_cases hlt : p ≤ 2 * j + r
  · rw [Nat.choose_eq_zero_of_lt (show p + r < 2 * j + 2 * r + 1 by omega),
      Nat.choose_eq_zero_of_lt (show p - 1 < 2 * j + r by omega)]
    ring
  · have hle : 2 * j + r ≤ p - 1 := by omega
    set D := r.factorial * (2 * j + r).factorial * (2 * j + 2 * r + 1).factorial *
        (p - 1 - (2 * j + r)).factorial * p.factorial
    have hpos : 0 < D := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have f1 := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * j + 2 * r by omega)
    have f2 := Nat.choose_mul_factorial_mul_factorial (show 2 * j + 2 * r + 1 ≤ p + r by omega)
    have f3 := Nat.choose_mul_factorial_mul_factorial (show r ≤ p + r by omega)
    have f4 := Nat.choose_mul_factorial_mul_factorial hle
    have s1 : 2 * j + 2 * r - r = 2 * j + r := by omega
    have s2 : p + r - (2 * j + 2 * r + 1) = p - 1 - (2 * j + r) := by omega
    have s3 : p + r - r = p := by omega
    rw [s1] at f1; rw [s2] at f2; rw [s3] at f3
    have hfac1 : (2 * j + 2 * r + 1) * (2 * j + 2 * r).factorial = (2 * j + 2 * r + 1).factorial :=
      (Nat.factorial_succ (2 * j + 2 * r)).symm
    have hfac2 : p * (p - 1).factorial = p.factorial := by
      obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : p ≠ 0)
      simp [Nat.factorial_succ]
    calc (2 * j + 2 * r + 1) * (2 * j + 2 * r).choose r * (p + r).choose (2 * j + 2 * r + 1) * D
        = (2 * j + 2 * r + 1) * ((2 * j + 2 * r).choose r * r.factorial * (2 * j + r).factorial) *
          ((p + r).choose (2 * j + 2 * r + 1) * (2 * j + 2 * r + 1).factorial *
            (p - 1 - (2 * j + r)).factorial) * p.factorial := by dsimp [D]; ring
      _ = ((2 * j + 2 * r + 1) * (2 * j + 2 * r).factorial) * (p + r).factorial * p.factorial := by
          rw [f1, f2]
      _ = (2 * j + 2 * r + 1).factorial * (p + r).factorial * (p * (p - 1).factorial) := by
          rw [hfac1, ← hfac2]
      _ = p * ((p + r).choose r * r.factorial * p.factorial) *
          ((p - 1).choose (2 * j + r) * (2 * j + r).factorial * (p - 1 - (2 * j + r)).factorial) *
          (2 * j + 2 * r + 1).factorial := by
          rw [f3, f4]; ring
      _ = p * (p + r).choose r * (p - 1).choose (2 * j + r) * D := by dsimp [D]; ring

private lemma sum_alt_telescoping (f : ℕ → ℤ) (n : ℕ) :
    ∑ k ∈ Finset.range n, (-1 : ℤ) ^ k * (f (k + 1) + f k) =
      f 0 - (-1 : ℤ) ^ n * f n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, pow_succ]
    ring

private lemma sum_alt_linear_choose_sq_exact (p j : ℕ) (hp1 : 1 ≤ p) (hpodd : p % 2 = 1) :
    ((2 * j).choose j : ℤ) *
      ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
        (k.choose (2 * j) : ℤ) ^ 2 =
    (p : ℤ) * ∑ r ∈ Finset.range (j + 1),
      ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) * ((p + r).choose r : ℤ) *
        ((p - 1).choose (2 * j + r) : ℤ) := by
  rw [Finset.mul_sum]
  have hexp : ∀ k ∈ Finset.range p,
      ((2 * j).choose j : ℤ) *
        ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * (k.choose (2 * j) : ℤ) ^ 2) =
      ∑ r ∈ Finset.range (j + 1),
        ((2 * j + 2 * r + 1 : ℤ) * ((2 * j + 2 * r).choose r : ℤ) *
          ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) *
        ((-1 : ℤ) ^ k * (((k + 1 + r).choose (2 * j + 2 * r + 1) : ℤ) +
          ((k + r).choose (2 * j + 2 * r + 1) : ℤ))) := by
    intro k _
    have hsq : (((2 * j).choose j * (k.choose (2 * j)) ^ 2 : ℕ) : ℤ) =
        ((∑ r ∈ Finset.range (j + 1),
          (2 * j + 2 * r).choose r * (2 * j + r).choose j * j.choose r *
            (k + r).choose (2 * j + 2 * r) : ℕ) : ℤ) := by
      exact_mod_cast choose_sq_mul_central_eq_sum j k
    push_cast at hsq
    calc ((2 * j).choose j : ℤ) *
            ((-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * (k.choose (2 * j) : ℤ) ^ 2)
        = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
            (((2 * j).choose j : ℤ) * (k.choose (2 * j) : ℤ) ^ 2) := by ring
      _ = (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
            ∑ r ∈ Finset.range (j + 1),
              ((2 * j + 2 * r).choose r : ℤ) * ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) *
                ((k + r).choose (2 * j + 2 * r) : ℤ) := by rw [hsq]
      _ = ∑ r ∈ Finset.range (j + 1),
            (-1 : ℤ) ^ k * (((2 * j + 2 * r).choose r : ℤ) * ((2 * j + r).choose j : ℤ) *
              (j.choose r : ℤ)) *
            ((2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * ((k + r).choose (2 * j + 2 * r) : ℤ)) := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl ?_
          intro r _; ring
      _ = _ := by
          refine Finset.sum_congr rfl ?_
          intro r _
          rw [mul_choose_eq_choose_add_choose j r k, show k + 1 + r = k + r + 1 by omega]
          ring
  rw [Finset.sum_congr rfl hexp, Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl ?_
  intro r _
  rw [← Finset.mul_sum, sum_alt_telescoping (fun k => ((k + r).choose (2 * j + 2 * r + 1) : ℤ)) p]
  have h0 : (0 + r).choose (2 * j + 2 * r + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
  have hneg : (-1 : ℤ) ^ p = -1 := Odd.neg_one_pow (Nat.odd_iff.mpr hpodd)
  rw [h0, Nat.cast_zero, hneg]
  have hm : (((2 * j + 2 * r + 1) * (2 * j + 2 * r).choose r *
      (p + r).choose (2 * j + 2 * r + 1) : ℕ) : ℤ) =
      ((p * (p + r).choose r * (p - 1).choose (2 * j + r) : ℕ) : ℤ) := by
    exact_mod_cast choose_mul_succ_choose_eq_mul_choose_choose p j r hp1
  push_cast at hm
  calc ((2 * (j : ℤ) + 2 * (r : ℤ) + 1) * ((2 * j + 2 * r).choose r : ℤ) *
          ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) *
        (0 - -1 * ((p + r).choose (2 * j + 2 * r + 1) : ℤ))
      = ((2 * (j : ℤ) + 2 * (r : ℤ) + 1) * ((2 * j + 2 * r).choose r : ℤ) *
          ((p + r).choose (2 * j + 2 * r + 1) : ℤ)) *
        (((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) := by ring
    _ = ((p : ℤ) * ((p + r).choose r : ℤ) * ((p - 1).choose (2 * j + r) : ℤ)) *
        (((2 * j + r).choose j : ℤ) * (j.choose r : ℤ)) := by rw [hm]
    _ = (p : ℤ) * (((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) * ((p + r).choose r : ℤ) *
          ((p - 1).choose (2 * j + r) : ℤ)) := by ring

private lemma sum_alt_neg_one_pow_choose_mul (j : ℕ) :
    ∑ r ∈ Finset.range (j + 1), (-1 : ℤ) ^ r * (j.choose r : ℤ) * ((2 * j + r).choose j : ℤ) =
      (-1 : ℤ) ^ j := by
  have hpoly : ∑ r ∈ Finset.range (j + 1),
      C ((-1 : ℤ) ^ r * (j.choose r : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * j + r) =
      (1 + X : Polynomial ℤ) ^ (2 * j) * (-X : Polynomial ℤ) ^ j := by
    have h1 : ∑ r ∈ Finset.range (j + 1),
        C ((-1 : ℤ) ^ r * (j.choose r : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * j + r) =
        (1 + X : Polynomial ℤ) ^ (2 * j) *
          ∑ r ∈ Finset.range (j + 1),
            (-(1 + X : Polynomial ℤ)) ^ r * 1 ^ (j - r) * ((j.choose r : ℕ) : Polynomial ℤ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro r _
      rw [pow_add, one_pow, mul_one, map_mul, map_pow, map_neg, map_one, map_natCast,
        neg_pow (1 + X : Polynomial ℤ) r]
      ring
    rw [h1, ← add_pow]
    have h2 : -(1 + X : Polynomial ℤ) + 1 = -X := by ring
    rw [h2]
  have hL : (∑ r ∈ Finset.range (j + 1),
      C ((-1 : ℤ) ^ r * (j.choose r : ℤ)) * (1 + X : Polynomial ℤ) ^ (2 * j + r)).coeff j =
      ∑ r ∈ Finset.range (j + 1), (-1 : ℤ) ^ r * (j.choose r : ℤ) * ((2 * j + r).choose j : ℤ) := by
    rw [finsetSum_coeff]
    refine Finset.sum_congr rfl ?_
    intro r _
    rw [coeff_C_mul, coeff_one_add_X_pow]
  have hR : ((1 + X : Polynomial ℤ) ^ (2 * j) * (-X : Polynomial ℤ) ^ j).coeff j = (-1 : ℤ) ^ j := by
    have hneg : (-X : Polynomial ℤ) ^ j = C ((-1 : ℤ) ^ j) * X ^ j := by
      rw [neg_pow, map_pow, map_neg, map_one]
    rw [hneg, show (1 + X : Polynomial ℤ) ^ (2 * j) * (C ((-1 : ℤ) ^ j) * X ^ j) =
      C ((-1 : ℤ) ^ j) * ((1 + X : Polynomial ℤ) ^ (2 * j) * X ^ j) by ring,
      coeff_C_mul, coeff_mul_X_pow', if_pos le_rfl, Nat.sub_self, coeff_one_add_X_pow,
      Nat.choose_zero_right]
    simp
  rw [← hL, hpoly, hR]

private lemma choose_add_prime_mod_p (p : ℕ) [Fact p.Prime] (r : ℕ) (hr : r < p) :
    (((p + r).choose r : ℕ) : ZMod p) = 1 := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hih := ih (by omega)
    have hr_ne : ((r + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff (r + 1) p).mp h0
      exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos r) hr hdvd
    apply mul_left_cancel₀ hr_ne
    have hnat : (r + 1) * (p + r + 1).choose (r + 1) = (p + r + 1) * (p + r).choose r :=
      mul_choose_succ (p + r) r
    have hcast : ((r + 1 : ℕ) : ZMod p) * (((p + r + 1).choose (r + 1) : ℕ) : ZMod p) =
        ((p + r + 1 : ℕ) : ZMod p) * (((p + r).choose r : ℕ) : ZMod p) := by
      simpa only [Nat.cast_mul] using congrArg (Nat.cast : ℕ → ZMod p) hnat
    have hadd : p + (r + 1) = p + r + 1 := by omega
    rw [hadd, hcast, hih, mul_one, mul_one]
    push_cast
    rw [ZMod.natCast_self, zero_add]

private lemma choose_p_sub_one_mod_p (p : ℕ) [Fact p.Prime] (m : ℕ) (hm : m < p) :
    (((p - 1).choose m : ℕ) : ZMod p) = (-1 : ZMod p) ^ m := by
  have h := choose_p_sub_one_sub_mod_p p 0 m (by omega)
  simpa using h

private lemma sum_alt_linear_choose_sq_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (j : ℕ) (hj : j ≤ p / 2) :
    (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
        (k.choose (2 * j) : ℤ) ^ 2) ≡
      (p : ℤ) * (16 : ℤ) ^ j * ((2 * j).choose j : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  have hpodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hp1 : 1 ≤ p := hp.one_le
  have hexact := sum_alt_linear_choose_sq_exact p j hp1 hpodd
  have hrew : (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
      (∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
        (k.choose (2 * j) : ℤ) ^ 2) =
      (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) *
        (((2 * j).choose j : ℤ) *
          ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) *
            (k.choose (2 * j) : ℤ) ^ 2) := by ring
  rw [hrew, hexact]
  have hsum_mod :
      (∑ r ∈ Finset.range (j + 1),
        ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) * ((p + r).choose r : ℤ) *
          ((p - 1).choose (2 * j + r) : ℤ)) ≡
      (∑ r ∈ Finset.range (j + 1),
        (-1 : ℤ) ^ r * (j.choose r : ℤ) * ((2 * j + r).choose j : ℤ)) [ZMOD (p : ℤ)] := by
    refine modEq_sum (Finset.range (j + 1)) _ _ _ ?_
    intro r hr
    have hrj : r ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hr)
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have hpr : (((p + r).choose r : ℕ) : ZMod p) = 1 :=
      choose_add_prime_mod_p p r (by omega)
    rw [hpr, mul_one]
    by_cases hlt : 2 * j + r < p
    · rw [choose_p_sub_one_mod_p p (2 * j + r) hlt]
      have hpow : (-1 : ZMod p) ^ (2 * j + r) = (-1 : ZMod p) ^ r := by
        rw [pow_add, pow_mul]; norm_num
      rw [hpow]
      ring
    · have hzero : (((2 * j + r).choose j : ℕ) : ZMod p) = 0 := by
        rw [ZMod.natCast_eq_zero_iff]
        have hfac := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j + r by omega)
        have hdvd_num : p ∣ (2 * j + r).factorial := Nat.dvd_factorial hp.pos (by omega)
        rw [← hfac] at hdvd_num
        have hnot1 : ¬ p ∣ j.factorial := prime_not_dvd_factorial_of_lt hp (by omega)
        have hnot2 : ¬ p ∣ (2 * j + r - j).factorial := prime_not_dvd_factorial_of_lt hp (by omega)
        rcases hp.dvd_mul.mp hdvd_num with h1 | h2
        · rcases hp.dvd_mul.mp h1 with ha | hb
          · exact ha
          · exact absurd hb hnot1
        · exact absurd h2 hnot2
      rw [hzero]
      ring
  rw [sum_alt_neg_one_pow_choose_mul j] at hsum_mod
  have hmul_p :
      (p : ℤ) * (∑ r ∈ Finset.range (j + 1),
        ((2 * j + r).choose j : ℤ) * (j.choose r : ℤ) * ((p + r).choose r : ℤ) *
          ((p - 1).choose (2 * j + r) : ℤ)) ≡
      (p : ℤ) * (-1 : ℤ) ^ j [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd] at hsum_mod ⊢
    rcases hsum_mod with ⟨c, hc⟩
    refine ⟨c, ?_⟩
    linear_combination (p : ℤ) * hc
  have hfin := hmul_p.mul_left ((-16 : ℤ) ^ j * ((2 * j).choose j : ℤ))
  have hrhs : (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) * ((p : ℤ) * (-1 : ℤ) ^ j) =
      (p : ℤ) * (16 : ℤ) ^ j * ((2 * j).choose j : ℤ) := by
    have h16 : (-16 : ℤ) ^ j * (-1 : ℤ) ^ j = (16 : ℤ) ^ j := by
      rw [← mul_pow]; norm_num
    linear_combination (p : ℤ) * ((2 * j).choose j : ℤ) * h16
  rw [hrhs] at hfin
  exact hfin

/-! #### Exact closed form for $\sum_{k=0}^m (21k+8)\binom{2k}{k}^3$ -/

private def teleG (m k : ℕ) : ℕ :=
  if k = 0 then 0 else (12 * m + 8 * k) * ((m - 1 + k).choose (k - 1)) ^ 2

private lemma teleG_step (m k : ℕ) (hm : 1 ≤ m) :
    teleG m (k + 1) + 4 * m * ((m - 1 + k).choose k) ^ 2 =
      teleG m k + 8 * (2 * m + 1) * ((m + k).choose k) ^ 2 := by
  cases k with
  | zero =>
    simp [teleG]
    ring
  | succ k =>
    have hpos : 0 < (m + (k + 1)) ^ 2 := by positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    simp only [teleG, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
    have h1 : (m - 1 + (k + 1)) = m + k := by omega
    have h2 : (m - 1 + (k + 1 + 1)) = m + k + 1 := by omega
    rw [h1, h2]
    have hc1 : (m + k + 1) * (m + k).choose k = (m + k + 1).choose (k + 1) * (k + 1) := by
      have := mul_choose_succ (m + k) k; linarith
    have hc2 : (m + k + 1) * (m + k).choose (k + 1) = (m + k + 1).choose (k + 1) * m := by
      have hsym1 : (m + k + 1).choose (k + 1) = (m + k + 1).choose m :=
        Nat.choose_symm_of_eq_add (by omega)
      have hsym2 : (m + k).choose (k + 1) = (m + k).choose (m - 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hsym1, hsym2]
      have hsucc := mul_choose_succ (m + k) (m - 1)
      have hm1 : m - 1 + 1 = m := by omega
      rw [hm1] at hsucc
      linarith
    have hmk : m + (k + 1) = m + k + 1 := by omega
    rw [hmk]
    have hsq1 : ((m + k).choose k * (m + k + 1)) ^ 2 =
        ((m + k + 1).choose (k + 1) * (k + 1)) ^ 2 := by rw [mul_comm, hc1]
    have hsq2 : ((m + k).choose (k + 1) * (m + k + 1)) ^ 2 =
        ((m + k + 1).choose (k + 1) * m) ^ 2 := by rw [mul_comm, hc2]
    calc ((12 * m + 8 * (k + 1 + 1)) * (m + k + 1).choose (k + 1) ^ 2 +
            4 * m * (m + k).choose (k + 1) ^ 2) * (m + k + 1) ^ 2
        = (12 * m + 8 * (k + 1 + 1)) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 +
            4 * m * ((m + k).choose (k + 1) * (m + k + 1)) ^ 2 := by ring
      _ = (12 * m + 8 * (k + 1 + 1)) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 +
            4 * m * ((m + k + 1).choose (k + 1) * m) ^ 2 := by rw [hsq2]
      _ = (12 * m + 8 * (k + 1)) * ((m + k + 1).choose (k + 1) * (k + 1)) ^ 2 +
            8 * (2 * m + 1) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 := by ring
      _ = (12 * m + 8 * (k + 1)) * ((m + k).choose k * (m + k + 1)) ^ 2 +
            8 * (2 * m + 1) * (m + k + 1).choose (k + 1) ^ 2 * (m + k + 1) ^ 2 := by rw [← hsq1]
      _ = ((12 * m + 8 * (k + 1)) * (m + k).choose k ^ 2 +
            8 * (2 * m + 1) * (m + k + 1).choose (k + 1) ^ 2) * (m + k + 1) ^ 2 := by ring

private lemma sum_teleG_step (m K : ℕ) (hm : 1 ≤ m) :
    teleG m K + 4 * m * ∑ k ∈ Finset.range K, ((m - 1 + k).choose k) ^ 2 =
      8 * (2 * m + 1) * ∑ k ∈ Finset.range K, ((m + k).choose k) ^ 2 := by
  induction K with
  | zero => simp [teleG]
  | succ K ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, mul_add, mul_add]
    have hstep := teleG_step m K hm
    linarith

private lemma two_mul_choose_pred (m : ℕ) (hm : 1 ≤ m) :
    2 * (2 * m - 1).choose (m - 1) = (2 * m).choose m := by
  have h := mul_choose_succ (2 * m - 1) (m - 1)
  have h1 : 2 * m - 1 + 1 = 2 * m := by omega
  have h2 : m - 1 + 1 = m := by omega
  rw [h1, h2] at h
  have hpos : 0 < m := by omega
  apply Nat.eq_of_mul_eq_mul_right hpos
  linarith

private lemma sum_21k_add_8_central_cube_exact (m : ℕ) :
    ∑ k ∈ Finset.range (m + 1), (21 * k + 8) * ((2 * k).choose k) ^ 3 =
      8 * (m + 1) * (2 * m + 1).choose m * ∑ k ∈ Finset.range (m + 1), ((m + k).choose k) ^ 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    have hrec := sum_teleG_step (m + 1) (m + 1) (by omega)
    have hGmm : teleG (m + 1) (m + 1) = 5 * (m + 1) * ((2 * (m + 1)).choose (m + 1)) ^ 2 := by
      simp only [teleG, Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel]
      have hsub : m + (m + 1) = 2 * (m + 1) - 1 := by omega
      rw [hsub]
      have h2c := two_mul_choose_pred (m + 1) (by omega)
      have hm1 : m + 1 - 1 = m := by omega
      rw [hm1] at h2c
      calc (12 * (m + 1) + 8 * (m + 1)) * (2 * (m + 1) - 1).choose m ^ 2
          = 5 * (m + 1) * (2 * (2 * (m + 1) - 1).choose m) ^ 2 := by ring
        _ = 5 * (m + 1) * (2 * (m + 1)).choose (m + 1) ^ 2 := by rw [h2c]
    have hBm : ∑ k ∈ Finset.range (m + 1 + 1), ((m + 1 + k).choose k) ^ 2 =
        (∑ k ∈ Finset.range (m + 1), ((m + 1 + k).choose k) ^ 2) +
          ((2 * (m + 1)).choose (m + 1)) ^ 2 := by
      rw [Finset.sum_range_succ, show m + 1 + (m + 1) = 2 * (m + 1) by omega]
    have hBrec : 8 * (2 * (m + 1) + 1) *
          (∑ k ∈ Finset.range (m + 1 + 1), ((m + 1 + k).choose k) ^ 2) =
        4 * (m + 1) * (∑ k ∈ Finset.range (m + 1), ((m + k).choose k) ^ 2) +
          (21 * (m + 1) + 8) * ((2 * (m + 1)).choose (m + 1)) ^ 2 := by
      rw [hBm, mul_add]
      have hsimp : m + 1 - 1 = m := by omega
      rw [hGmm, hsimp] at hrec
      linarith
    have h2c := two_mul_choose_pred (m + 1) (by omega)
    have hm1 : m + 1 - 1 = m := by omega
    have h2m1 : 2 * (m + 1) - 1 = 2 * m + 1 := by omega
    rw [hm1, h2m1] at h2c
    have hsucc_c : (m + 1 + 1) * (2 * (m + 1) + 1).choose (m + 1) =
        (2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1) := by
      have hsym : (2 * (m + 1) + 1).choose (m + 1) = (2 * (m + 1) + 1).choose (m + 1 + 1) :=
        Nat.choose_symm_of_eq_add (by omega)
      rw [hsym]
      exact mul_choose_succ (2 * (m + 1)) (m + 1)
    calc 8 * (m + 1) * (2 * m + 1).choose m *
            (∑ k ∈ Finset.range (m + 1), ((m + k).choose k) ^ 2) +
          (21 * (m + 1) + 8) * (2 * (m + 1)).choose (m + 1) ^ 3
        = (2 * (m + 1)).choose (m + 1) *
            (4 * (m + 1) * (∑ k ∈ Finset.range (m + 1), ((m + k).choose k) ^ 2) +
              (21 * (m + 1) + 8) * (2 * (m + 1)).choose (m + 1) ^ 2) := by
            rw [← h2c]; ring
      _ = (2 * (m + 1)).choose (m + 1) *
            (8 * (2 * (m + 1) + 1) *
              (∑ k ∈ Finset.range (m + 1 + 1), ((m + 1 + k).choose k) ^ 2)) := by
            rw [← hBrec]
      _ = 8 * ((2 * (m + 1) + 1) * (2 * (m + 1)).choose (m + 1)) *
            (∑ k ∈ Finset.range (m + 1 + 1), ((m + 1 + k).choose k) ^ 2) := by ring
      _ = 8 * (m + 1 + 1) * (2 * (m + 1) + 1).choose (m + 1) *
            (∑ k ∈ Finset.range (m + 1 + 1), ((m + 1 + k).choose k) ^ 2) := by
            rw [← hsucc_c]; ring

private lemma choose_half_add_mod_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2)
    (k : ℕ) (hk : k ≤ p / 2) :
    (((p / 2 + k).choose k : ℕ) : ZMod p) = (-1 : ZMod p) ^ k * (((p / 2).choose k : ℕ) : ZMod p) := by
  have hp : p.Prime := Fact.out
  have hodd := hp.eq_two_or_odd.resolve_left hp2
  have hsub : p - 1 - p / 2 = p / 2 := by omega
  have h := choose_p_sub_one_sub_mod_p p (p / 2) k (by omega)
  rw [hsub] at h
  have hsq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
    rw [← mul_pow]; norm_num
  calc (((p / 2 + k).choose k : ℕ) : ZMod p)
      = ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) * (((p / 2 + k).choose k : ℕ) : ZMod p) := by
          rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ k * ((-1 : ZMod p) ^ k * (((p / 2 + k).choose k : ℕ) : ZMod p)) := by ring
    _ = (-1 : ZMod p) ^ k * (((p / 2).choose k : ℕ) : ZMod p) := by rw [← h]

private lemma sum_21k_add_8_central_cube_modEq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) :
    (∑ k ∈ Finset.range (p / 2 + 1), (21 * (k : ℤ) + 8) * ((2 * k).choose k : ℤ) ^ 3) ≡
      8 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
  have hp : p.Prime := Fact.out
  set h := p / 2
  have h2h : 2 * h + 1 = p := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hexact : ((∑ k ∈ Finset.range (h + 1), (21 * k + 8) * ((2 * k).choose k) ^ 3 : ℕ) : ℤ) =
      ((8 * (h + 1) * (2 * h + 1).choose h *
        ∑ k ∈ Finset.range (h + 1), ((h + k).choose k) ^ 2 : ℕ) : ℤ) := by
    exact_mod_cast sum_21k_add_8_central_cube_exact h
  push_cast at hexact
  rw [hexact]
  have hp_choose : (h + 1) * (2 * h + 1).choose h = p * (p - 1).choose h := by
    rw [h2h]
    have hsym : p.choose h = p.choose (h + 1) := Nat.choose_symm_of_eq_add (by omega)
    rw [hsym]
    have hs := mul_choose_succ (p - 1) h
    have hp1 : p - 1 + 1 = p := by omega
    rw [hp1] at hs
    exact hs
  have hp_choose_z : (((h : ℤ) + 1) * ((2 * h + 1).choose h : ℤ)) =
      (p : ℤ) * ((p - 1).choose h : ℤ) := by exact_mod_cast hp_choose
  have hrew : 8 * ((h : ℤ) + 1) * ((2 * h + 1).choose h : ℤ) *
        (∑ k ∈ Finset.range (h + 1), ((h + k).choose k : ℤ) ^ 2) =
      (p : ℤ) * (8 * ((p - 1).choose h : ℤ) *
        (∑ k ∈ Finset.range (h + 1), ((h + k).choose k : ℤ) ^ 2)) := by
    linear_combination 8 * (∑ k ∈ Finset.range (h + 1), ((h + k).choose k : ℤ) ^ 2) * hp_choose_z
  rw [hrew]
  have hmod_p : 8 * ((p - 1).choose h : ℤ) *
        (∑ k ∈ Finset.range (h + 1), ((h + k).choose k : ℤ) ^ 2) ≡ 8 [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    push_cast
    have hsum_z : (∑ k ∈ Finset.range (h + 1), (((h + k).choose k : ℕ) : ZMod p) ^ 2) =
        ∑ k ∈ Finset.range (h + 1), ((h.choose k : ℕ) : ZMod p) ^ 2 := by
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [choose_half_add_mod_p p hp2 k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), mul_pow]
      have hsq : ((-1 : ZMod p) ^ k) ^ 2 = 1 := by
        rw [← pow_mul, mul_comm, pow_mul]; norm_num
      rw [hsq, one_mul]
    rw [hsum_z]
    have hvand : ∑ k ∈ Finset.range (h + 1), (h.choose k) ^ 2 = (2 * h).choose h := by
      have ha := add_choose_eq_sum_range h h h
      rw [show h + h = 2 * h by omega] at ha
      rw [ha]
      refine Finset.sum_congr rfl ?_
      intro k hk
      rw [Nat.choose_symm (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)), sq]
    have hvand_z : (∑ k ∈ Finset.range (h + 1), ((h.choose k : ℕ) : ZMod p) ^ 2) =
        (((p - 1).choose h : ℕ) : ZMod p) := by
      have hcast := congrArg (Nat.cast : ℕ → ZMod p) hvand
      push_cast at hcast
      simpa [show p - 1 = 2 * h by omega] using hcast
    rw [hvand_z, choose_p_sub_one_mod_p p h (by omega)]
    have hsq : (-1 : ZMod p) ^ h * (-1 : ZMod p) ^ h = 1 := by
      rw [← pow_add, ← two_mul, pow_mul]; norm_num
    linear_combination (8 : ZMod p) * hsq
  rw [Int.modEq_iff_dvd] at hmod_p ⊢
  rcases hmod_p with ⟨c, hc⟩
  refine ⟨c, ?_⟩
  linear_combination (p : ℤ) * hc

private lemma legendreSym_seven_three :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym 7 (3 : ℤ) = -1 := by
  have h3ne : ((3 : ℤ) : ZMod 7) ≠ 0 := by decide
  have hpow_ne : ((1 : ℤ) : ZMod 7) ≠ ((3 : ℤ) : ZMod 7) ^ (7 / 2) := by decide
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hpow := legendreSym.eq_pow 7 (3 : ℤ)
  rcases legendreSym.eq_one_or_neg_one (p := 7) (a := (3 : ℤ)) h3ne with h | h
  · rw [h] at hpow
    exact absurd hpow hpow_ne
  · exact h

private lemma legendreSym_neg_seven_eq (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp7 : p ≠ 7) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    legendreSym p (-7 : ℤ) = legendreSym 7 (p : ℤ) := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  have hp : p.Prime := Fact.out
  have hqr := legendreSym.quadratic_reciprocity (p := p) (q := 7) hp2 (by decide) hp7
  have h72 : 7 / 2 = 3 := by decide
  rw [h72] at hqr
  have hneg1 : legendreSym p (-1) = (-1 : ℤ) ^ (p / 2) := by
    have hpow := legendreSym.eq_pow p (-1)
    have h1 : ((legendreSym p (-1) : ℤ) : ZMod p) = (((-1 : ℤ) ^ (p / 2) : ℤ) : ZMod p) := by
      simpa using hpow
    have hne : (1 : ZMod p) ≠ (-1 : ZMod p) := by
      intro heq
      have h20 : (2 : ZMod p) = 0 := by linear_combination heq
      have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h20)
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hdvd)
    have hneg1_ne0 : ((-1 : ℤ) : ZMod p) ≠ 0 := by
      intro h0
      simp at h0
    rcases legendreSym.eq_one_or_neg_one (p := p) (a := (-1 : ℤ)) hneg1_ne0 with h | h
    · rw [h] at h1 ⊢
      rcases Nat.even_or_odd (p / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · rw [hk, ← two_mul, pow_mul]; norm_num
      · exfalso
        rw [hk, pow_succ, pow_mul] at h1
        norm_num at h1
        exact hne h1
    · rw [h] at h1 ⊢
      rcases Nat.even_or_odd (p / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
      · exfalso
        rw [hk, ← two_mul, pow_mul] at h1
        norm_num at h1
        exact hne h1.symm
      · rw [hk, pow_succ, pow_mul]; norm_num
  have hpow3 : (-1 : ℤ) ^ (p / 2 * 3) = (-1 : ℤ) ^ (p / 2) := by
    rw [mul_comm, pow_mul]; norm_num
  rw [hpow3] at hqr
  have h7p_ne0 : ((p : ℤ) : ZMod 7) ≠ 0 := by
    intro h0
    have hdvd : 7 ∣ p := (ZMod.natCast_eq_zero_iff p 7).mp (by simpa using h0)
    exact hp7 ((Nat.prime_dvd_prime_iff_eq (by decide : Nat.Prime 7) hp).mp hdvd).symm
  have h7p_sq : legendreSym 7 (p : ℤ) * legendreSym 7 (p : ℤ) = 1 := by
    rcases legendreSym.eq_one_or_neg_one (p := 7) (a := (p : ℤ)) h7p_ne0 with h | h <;>
      rw [h] <;> norm_num
  have hneg1_sq : (-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2) = 1 := by
    rw [← mul_pow]; norm_num
  have hmul : legendreSym p (-7 : ℤ) = legendreSym p (-1 : ℤ) * legendreSym p (7 : ℤ) := by
    rw [show (-7 : ℤ) = (-1 : ℤ) * 7 by norm_num, legendreSym.mul]
  rw [hmul, hneg1]
  simp only [Nat.cast_ofNat] at hqr
  calc (-1 : ℤ) ^ (p / 2) * legendreSym p 7
      = (-1 : ℤ) ^ (p / 2) * ((legendreSym 7 (p : ℤ) * legendreSym 7 (p : ℤ)) * legendreSym p 7) := by
          rw [h7p_sq, one_mul]
    _ = legendreSym 7 (p : ℤ) * ((-1 : ℤ) ^ (p / 2) * (legendreSym 7 (p : ℤ) * legendreSym p 7)) := by
          ring
    _ = legendreSym 7 (p : ℤ) * ((-1 : ℤ) ^ (p / 2) * (-1 : ℤ) ^ (p / 2)) := by rw [hqr]
    _ = legendreSym 7 (p : ℤ) := by rw [hneg1_sq, mul_one]

private lemma sum_16_pow_central_mod_p (p : ℕ) [Fact p.Prime] (hp2 : p ≠ 2) (hp3 : p ≠ 3)
    (hp7 : p ≠ 7) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ j ∈ Finset.range (p / 2 + 1), (16 : ℤ) ^ j * ((2 * j).choose j : ℤ)) ≡
      legendreSym 7 p [ZMOD (p : ℤ)] := by
  have hp : p.Prime := Fact.out
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  rw [← ZMod.intCast_eq_intCast_iff]
  push_cast
  set h := p / 2
  have h2h : 2 * h + 1 = p := by
    have hodd := hp.eq_two_or_odd.resolve_left hp2
    omega
  have hchoose : ∀ k ≤ h,
      (((2 * k).choose k : ℕ) : ZMod p) = (-4 : ZMod p) ^ k * ((h.choose k : ℕ) : ZMod p) := by
    intro k hk
    have hc := choose_half_mul_four_pow_mod_p p hp2 k hk
    have hsq : (-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k = 1 := by
      rw [← mul_pow]; norm_num
    have hm4 : (-1 : ZMod p) ^ k * (4 : ZMod p) ^ k = (-4 : ZMod p) ^ k := by
      rw [← mul_pow]; norm_num
    calc (((2 * k).choose k : ℕ) : ZMod p)
        = ((-1 : ZMod p) ^ k * (-1 : ZMod p) ^ k) * (((2 * k).choose k : ℕ) : ZMod p) := by
            rw [hsq, one_mul]
      _ = (-1 : ZMod p) ^ k * ((-1 : ZMod p) ^ k * (((2 * k).choose k : ℕ) : ZMod p)) := by ring
      _ = (-1 : ZMod p) ^ k * (((h.choose k : ℕ) : ZMod p) * (4 : ZMod p) ^ k) := by rw [← hc]
      _ = ((-1 : ZMod p) ^ k * (4 : ZMod p) ^ k) * ((h.choose k : ℕ) : ZMod p) := by ring
      _ = (-4 : ZMod p) ^ k * ((h.choose k : ℕ) : ZMod p) := by rw [hm4]
  have hsum : ∑ j ∈ Finset.range (h + 1), (16 : ZMod p) ^ j * (((2 * j).choose j : ℕ) : ZMod p) =
      ∑ j ∈ Finset.range (h + 1), (-64 : ZMod p) ^ j * (1 : ZMod p) ^ (h - j) * (h.choose j : ZMod p) := by
    refine Finset.sum_congr rfl ?_
    intro j hj
    rw [hchoose j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)), one_pow, mul_one]
    have h64 : (16 : ZMod p) ^ j * (-4 : ZMod p) ^ j = (-64 : ZMod p) ^ j := by
      rw [← mul_pow]; norm_num
    linear_combination ((h.choose j : ℕ) : ZMod p) * h64
  rw [hsum, ← add_pow]
  have h63 : (-64 + 1 : ZMod p) = (3 : ZMod p) ^ 2 * (-7 : ZMod p) := by norm_num
  rw [h63, mul_pow, ← pow_mul, show 2 * h = p - 1 by omega]
  have h3ne : (3 : ZMod p) ≠ 0 := by
    intro h0
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h0
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hdvd)
  rw [ZMod.pow_card_sub_one_eq_one h3ne, one_mul]
  have hpow_leg : (-7 : ZMod p) ^ h = (legendreSym p (-7) : ZMod p) := by
    have heq := legendreSym.eq_pow p (-7 : ℤ)
    simpa [h] using heq.symm
  rw [hpow_leg]
  congr 1
  exact legendreSym_neg_seven_eq p hp2 hp7

/-- **Main Theorem (OEIS A179537, Conjecture 4):**
For every prime $p \neq 7$,
$$
  \sum_{k=0}^{p-1} (42k + 37) (-1)^k \sum_{j=0}^k \binom{k}{j}^2 \binom{k-j}{j}^2 (-16)^j
  \equiv p \left(21 \left(\frac{p}{7}\right) + 16\right) \pmod{p^2}.
$$ -/
theorem sum_weighted_alt_a_modEq (p : ℕ) [Fact p.Prime] (hp7 : p ≠ 7) :
    letI : Fact (Nat.Prime 7) := ⟨by decide⟩
    (∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
      ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j)) ≡
      (p : ℤ) * (21 * legendreSym 7 p + 16) [ZMOD (p : ℤ) ^ 2] := by
  have : Fact (Nat.Prime 7) := ⟨by decide⟩
  by_cases hp2 : p = 2
  · subst hp2
    have hleg2 : legendreSym 7 ((2 : ℕ) : ℤ) = 1 := legendreSym_seven_two
    rw [hleg2]
    decide
  by_cases hp3 : p = 3
  · subst hp3
    have hleg3 : legendreSym 7 ((3 : ℕ) : ℤ) = -1 := legendreSym_seven_three
    rw [hleg3]
    decide
  set h := p / 2
  have hlhs :
      ∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
        ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
      21 * (∑ j ∈ Finset.range (h + 1), (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * (k.choose (2 * j) : ℤ) ^ 2) +
      2 * (∑ j ∈ Finset.range (h + 1), (21 * (j : ℤ) + 8) *
          ((-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
            ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2)) := by
    have hswap :
        ∑ k ∈ Finset.range p, ((42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
          ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
        ∑ j ∈ Finset.range (h + 1), (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (42 * (k : ℤ) + 37) * (k.choose (2 * j) : ℤ) ^ 2 := by
      have hinner : ∀ k ∈ Finset.range p,
          (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
            ∑ j ∈ Finset.range (k + 1), (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j =
          ∑ j ∈ Finset.range (h + 1),
            (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
              ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
        intro k hk
        have hkp : k < p := Finset.mem_range.mp hk
        rw [Finset.mul_sum]
        have hrewrite : ∀ j : ℕ,
            (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 =
              (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by
          intro j
          have hnat : ((k.choose j * (k - j).choose j : ℕ) : ℤ) =
              ((k.choose (2 * j) * (2 * j).choose j : ℕ) : ℤ) := by
            exact_mod_cast choose_mul_choose_sub_eq k j
          push_cast at hnat
          calc (k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2
              = ((k.choose j : ℤ) * ((k - j).choose j : ℤ)) ^ 2 := by ring
            _ = ((k.choose (2 * j) : ℤ) * ((2 * j).choose j : ℤ)) ^ 2 := by rw [hnat]
            _ = (k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 := by ring
        have h1 : ∑ j ∈ Finset.range (k + 1),
              (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
                ((k.choose j : ℤ) ^ 2 * ((k - j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) =
            ∑ j ∈ Finset.range (k + 1),
              (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
                ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j) := by
          refine Finset.sum_congr rfl ?_
          intro j _; rw [hrewrite j]
        rw [h1]
        set f : ℕ → ℤ := fun j =>
          (42 * (k : ℤ) + 37) * (-1 : ℤ) ^ k *
            ((k.choose (2 * j) : ℤ) ^ 2 * ((2 * j).choose j : ℤ) ^ 2 * (-16 : ℤ) ^ j)
        have hf_zero : ∀ j, k / 2 < j → f j = 0 := by
          intro j hj
          simp only [f, Nat.choose_eq_zero_of_lt (show k < 2 * j by omega), Nat.cast_zero]
          ring
        have hsub1 : Finset.range (k / 2 + 1) ⊆ Finset.range (k + 1) := Finset.range_mono (by omega)
        have hsub2 : Finset.range (k / 2 + 1) ⊆ Finset.range (h + 1) := Finset.range_mono (by omega)
        have eq1 : ∑ j ∈ Finset.range (k + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
          (Finset.sum_subset hsub1 (fun j _ hj => hf_zero j (by
            simp only [Finset.mem_range] at hj; omega))).symm
        have eq2 : ∑ j ∈ Finset.range (h + 1), f j = ∑ j ∈ Finset.range (k / 2 + 1), f j :=
          (Finset.sum_subset hsub2 (fun j _ hj => hf_zero j (by
            simp only [Finset.mem_range] at hj; omega))).symm
        exact eq1.trans eq2.symm
      rw [Finset.sum_congr rfl hinner, Finset.sum_comm]
      refine Finset.sum_congr rfl ?_
      intro j _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro k _; ring
    rw [hswap, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro j _
    simp only [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl ?_
    intro k _; ring
  rw [hlhs]
  have hpart1_step1 :
      21 * (∑ j ∈ Finset.range (h + 1), (-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
          ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (2 * (k : ℤ) + 1 - 2 * (j : ℤ)) * (k.choose (2 * j) : ℤ) ^ 2) ≡
      21 * (p : ℤ) * (∑ j ∈ Finset.range (h + 1), (16 : ℤ) ^ j * ((2 * j).choose j : ℤ)) [ZMOD (p : ℤ) ^ 2] := by
    have hs := (modEq_sum (Finset.range (h + 1)) _ _ _ (fun j hj =>
      sum_alt_linear_choose_sq_modEq p hp2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))).mul_left 21
    have hrhs : 21 * (∑ j ∈ Finset.range (h + 1), (p : ℤ) * (16 : ℤ) ^ j * ((2 * j).choose j : ℤ)) =
        21 * (p : ℤ) * (∑ j ∈ Finset.range (h + 1), (16 : ℤ) ^ j * ((2 * j).choose j : ℤ)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro j _; ring
    rwa [hrhs] at hs
  have hpart1_step2 :
      21 * (p : ℤ) * (∑ j ∈ Finset.range (h + 1), (16 : ℤ) ^ j * ((2 * j).choose j : ℤ)) ≡
      21 * (p : ℤ) * legendreSym 7 p [ZMOD (p : ℤ) ^ 2] := by
    have hmod := sum_16_pow_central_mod_p p hp2 hp3 hp7
    rw [Int.modEq_iff_dvd] at hmod ⊢
    rcases hmod with ⟨c, hc⟩
    refine ⟨21 * c, ?_⟩
    linear_combination 21 * (p : ℤ) * hc
  have hpart1 := hpart1_step1.trans hpart1_step2
  have hpart2_step1 :
      2 * (∑ j ∈ Finset.range (h + 1), (21 * (j : ℤ) + 8) *
          ((-16 : ℤ) ^ j * ((2 * j).choose j : ℤ) ^ 2 *
            ∑ k ∈ Finset.range p, (-1 : ℤ) ^ k * (k.choose (2 * j) : ℤ) ^ 2)) ≡
      2 * (∑ j ∈ Finset.range (h + 1), (21 * (j : ℤ) + 8) * ((2 * j).choose j : ℤ) ^ 3) [ZMOD (p : ℤ) ^ 2] := by
    refine Int.ModEq.mul_left 2 ?_
    refine modEq_sum (Finset.range (h + 1)) _ _ _ ?_
    intro j hj
    exact (sum_alt_choose_sq_modEq p hp2 j (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj))).mul_left _
  have hpart2_step2 :
      2 * (∑ j ∈ Finset.range (h + 1), (21 * (j : ℤ) + 8) * ((2 * j).choose j : ℤ) ^ 3) ≡
      16 * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    have h := (sum_21k_add_8_central_cube_modEq p hp2).mul_left 2
    rwa [show 2 * (8 * (p : ℤ)) = 16 * (p : ℤ) by ring] at h
  have hpart2 := hpart2_step1.trans hpart2_step2
  have htot := hpart1.add hpart2
  rwa [show 21 * (p : ℤ) * legendreSym 7 p + 16 * (p : ℤ) =
    (p : ℤ) * (21 * legendreSym 7 p + 16) by ring] at htot

end AlternatingCentralBinomialMod



