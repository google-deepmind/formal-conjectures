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

public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.IntervalCases

@[expose] public section

open scoped BigOperators

namespace Bala79727

/-- The partial sum $a(n) = \sum_{k=0}^n \binom{2k}{k}^3$. -/
def balaA (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), (Nat.choose (2 * k) k) ^ 3

/-- Harmonic sum $H_1(r) = \sum_{t=1}^r t^{-1}$ in `ZMod m`. -/
def harm1 (m r : ℕ) : ZMod m :=
  ∑ t ∈ Finset.Icc 1 r, (t : ZMod m)⁻¹

/-- Squared harmonic sum $H_2(r) = \sum_{t=1}^r t^{-2}$ in `ZMod m`. -/
def harm2 (m r : ℕ) : ZMod m :=
  ∑ t ∈ Finset.Icc 1 r, ((t : ZMod m)⁻¹) ^ 2

/-- Half-block sum $S_0(p) = \sum_{j=0}^{(p-1)/2} \binom{2j}{j}^3$. -/
def halfS0 (p : ℕ) : ℕ :=
  ∑ j ∈ Finset.range ((p - 1) / 2 + 1), (Nat.choose (2 * j) j) ^ 3

/-- Weighted half-block sum $S_1(p) = \sum_{j=0}^{(p-1)/2} j \binom{2j}{j}^3$ in `ZMod p`. -/
def halfS1 (p : ℕ) : ZMod p :=
  ∑ j ∈ Finset.range ((p - 1) / 2 + 1), (j : ZMod p) * ((Nat.choose (2 * j) j : ZMod p) ^ 3)

/-- Doubly-weighted half-block sum $S_2(p) = \sum_{j=0}^{(p-1)/2} j^2 \binom{2j}{j}^3$ in `ZMod p`. -/
def halfS2 (p : ℕ) : ZMod p :=
  ∑ j ∈ Finset.range ((p - 1) / 2 + 1), ((j : ZMod p) ^ 2) * ((Nat.choose (2 * j) j : ZMod p) ^ 3)

/-- First-order harmonic sum $T_1(p) = \sum_{r=0}^{(p-1)/2} \binom{2r}{r}^3 (H_1(2r) - H_1(r))$ in `ZMod p`. -/
def halfT1 (p : ℕ) : ZMod p :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
    ((Nat.choose (2 * r) r : ZMod p) ^ 3) * (harm1 p (2 * r) - harm1 p r)

/-- Second-order harmonic sum $C_r(p)$ in `ZMod p`. -/
def halfCr (p : ℕ) : ZMod p :=
  ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
    ((Nat.choose (2 * r) r : ZMod p) ^ 3) *
      (18 * (harm1 p (2 * r) - harm1 p r) ^ 2 + 3 * (harm2 p r - 2 * harm2 p (2 * r)))

/-! ### Part 1: Vanishing of $\binom{2k}{k}$ modulo $p$ via Lucas's theorem -/

/-- If $p$ is an odd prime and $k \bmod p > (p - 1) / 2$, then $p \mid \binom{2k}{k}$. -/
lemma p_dvd_centralBinom_of_mod_gt {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hmod : (p - 1) / 2 < k % p) : p ∣ Nat.choose (2 * k) k := by
  have : Fact p.Prime := ⟨hp⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hkp : k % p < p := Nat.mod_lt k hp.pos
  have h2mod : (2 * k) % p = 2 * (k % p) - p := by
    have hdiv := Nat.div_add_mod k p
    have h1 : 2 * k = (2 * (k / p) + 1) * p + (2 * (k % p) - p) := by
      have hle : p ≤ 2 * (k % p) := by omega
      zify [hle]
      zify at hdiv
      linarith
    rw [h1, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (by omega)]
  have hlt : (2 * k) % p < k % p := by omega
  have hzero : Nat.choose ((2 * k) % p) (k % p) = 0 := Nat.choose_eq_zero_of_lt hlt
  have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * k) (k := k)
  rw [hzero, zero_mul] at hlucas
  exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hlucas)

/-- If $p$ is an odd prime, $k < p^2$, and $k / p > (p - 1) / 2$, then $p \mid \binom{2k}{k}$. -/
lemma p_dvd_centralBinom_of_div_gt {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hk : k < p ^ 2) (hdiv : (p - 1) / 2 < k / p) : p ∣ Nat.choose (2 * k) k := by
  by_cases hmod : (p - 1) / 2 < k % p
  · exact p_dvd_centralBinom_of_mod_gt hp hp2 hmod
  · push Not at hmod
    have : Fact p.Prime := ⟨hp⟩
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have h2div : (2 * k) / p = 2 * (k / p) := by
      have hdm := Nat.div_add_mod k p
      have h1 : 2 * k = p * (2 * (k / p)) + 2 * (k % p) := by nlinarith
      have h2lt : 2 * (k % p) < p := by omega
      rw [h1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt h2lt, add_zero]
    have hlucas := Choose.choose_modEq_choose_mod_mul_choose_div_nat (p := p) (n := 2 * k) (k := k)
    rw [h2div] at hlucas
    have hq_lt : k / p < p := by
      rw [Nat.div_lt_iff_lt_mul hp.pos]; simpa [sq] using hk
    have hdvd_q : p ∣ Nat.choose (2 * (k / p)) (k / p) :=
      p_dvd_centralBinom_of_mod_gt hp hp2 (by rwa [Nat.mod_eq_of_lt hq_lt])
    have hmod0 : Nat.choose (2 * k) k % p = 0 := by
      have h1 : Nat.choose (2 * k) k % p =
          (Nat.choose ((2 * k) % p) (k % p) * Nat.choose (2 * (k / p)) (k / p)) % p := hlucas
      rw [h1]
      exact Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hdvd_q _)
    exact Nat.dvd_of_mod_eq_zero hmod0

/-- Cube of a multiple of $p$ is divisible by $p^3$. -/
lemma p3_dvd_cube_of_p_dvd {p a : ℕ} (h : p ∣ a) : p ^ 3 ∣ a ^ 3 :=
  pow_dvd_pow_of_dvd h 3

/-! ### Part 2: Wolstenholme's theorem for prime $p \ge 5$ -/

lemma coprime_of_lt_prime {p t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (ht2 : t < p) :
    Nat.Coprime t p :=
  (hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht1 ht2)).symm

lemma isUnit_natCast_zmod_pow {p k t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (ht2 : t < p) :
    IsUnit (t : ZMod (p ^ k)) :=
  (ZMod.isUnit_iff_coprime t (p ^ k)).mpr ((coprime_of_lt_prime hp ht1 ht2).pow_right k)

lemma mul_inv_natCast_zmod_pow {p k t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (ht2 : t < p) :
    (t : ZMod (p ^ k)) * (t : ZMod (p ^ k))⁻¹ = 1 :=
  ZMod.mul_inv_of_unit _ (isUnit_natCast_zmod_pow hp ht1 ht2)

/-- For prime $p \ge 5$, $\sum_{t=1}^{p-1} t^{-2} = 0$ in `ZMod p`. -/
lemma harm2_p_sub_one_eq_zero {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    harm2 p (p - 1) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  -- Multiply by 2^2 = 4 in ZMod p: the map t ↦ (2*t) permutes {1..p-1} in ZMod p!
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h0)
    have := Nat.le_of_dvd (by decide) this; omega
  have h4ne : (4 : ZMod p) - 1 ≠ 0 := by
    intro h0
    have h3 : ((3 : ℕ) : ZMod p) = 0 := by
      have : (4 : ZMod p) - 1 = (3 : ℕ) := by norm_num
      rwa [← this]
    have := (ZMod.natCast_eq_zero_iff 3 p).mp h3
    have := Nat.le_of_dvd (by decide) this; omega
  -- Rewrite harm2 as sum over all nonzero elements of ZMod p
  have hsum_eq : harm2 p (p - 1) = ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2 := by
    unfold harm2
    refine Finset.sum_bij (fun t _ => (t : ZMod p)) ?_ ?_ ?_ ?_
    · intro t ht
      rw [Finset.mem_Icc] at ht
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ _⟩
      intro h0
      have hdvd := (ZMod.natCast_eq_zero_iff t p).mp h0
      have := Nat.le_of_dvd (by omega) hdvd; omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      have ha' : a % p = a := Nat.mod_eq_of_lt (by omega)
      have hb' : b % p = b := Nat.mod_eq_of_lt (by omega)
      have := (ZMod.natCast_eq_natCast_iff' a b p).mp hab
      omega
    · intro x hx
      rw [Finset.mem_erase] at hx
      refine ⟨x.val, ?_, ZMod.natCast_zmod_val x⟩
      rw [Finset.mem_Icc]
      have hpos : 0 < x.val := Nat.pos_of_ne_zero (fun h0 => hx.1 (by rw [← ZMod.natCast_zmod_val x, h0]; simp))
      have hlt : x.val < p := x.val_lt
      omega
    · intro t _; rfl
  -- Now reindex x ↦ 2⁻¹ * x on Finset.univ.erase 0
  have hmul : (4 : ZMod p) * (∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2) =
      ∑ x ∈ Finset.univ.erase (0 : ZMod p), (x⁻¹) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun x _ => (2 : ZMod p)⁻¹ * x) ?_ ?_ ?_ ?_
    · intro x hx
      rw [Finset.mem_erase] at hx ⊢
      exact ⟨mul_ne_zero (inv_ne_zero h2ne) hx.1, Finset.mem_univ _⟩
    · intro a _ b _ hab
      exact mul_left_cancel₀ (inv_ne_zero h2ne) hab
    · intro y hy
      rw [Finset.mem_erase] at hy
      refine ⟨2 * y, Finset.mem_erase.mpr ⟨mul_ne_zero h2ne hy.1, Finset.mem_univ _⟩, ?_⟩
      rw [← mul_assoc, inv_mul_cancel₀ h2ne, one_mul]
    · intro x _
      rw [mul_inv, inv_inv, mul_pow]
      norm_num
  have hzero : ((4 : ZMod p) - 1) * harm2 p (p - 1) = 0 := by
    rw [hsum_eq]
    linear_combination hmul
  exact (mul_eq_zero.mp hzero).resolve_left h4ne

/-- For prime $p \ge 5$, $\sum_{t=1}^{p-1} t^{-1} = 0$ in `ZMod (p^2)` (Wolstenholme's theorem). -/
lemma harm1_p_sub_one_eq_zero_mod_p2 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    harm1 (p ^ 2) (p - 1) = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hp2 : p ≠ 2 := by omega
  have h2unit : IsUnit (2 : ZMod (p ^ 2)) := by
    simpa using isUnit_natCast_zmod_pow (p := p) (k := 2) (t := 2) hp (by omega) (by omega)
  -- Double the sum and pair t with p - t!
  have hdouble : (2 : ZMod (p ^ 2)) * harm1 (p ^ 2) (p - 1) =
      ∑ t ∈ Finset.Icc 1 (p - 1), ((t : ZMod (p ^ 2))⁻¹ + ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) := by
    rw [two_mul, Finset.sum_add_distrib]
    unfold harm1
    congr 1
    refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
    · intro t ht; rw [Finset.mem_Icc] at ht ⊢; omega
    · intro a ha b hb hab; rw [Finset.mem_Icc] at ha hb; omega
    · intro y hy; rw [Finset.mem_Icc] at hy
      exact ⟨p - y, Finset.mem_Icc.mpr (by omega), by omega⟩
    · intro t ht; rw [Finset.mem_Icc] at ht; congr 2; omega
  -- Each paired term equals p * (t * (p - t))⁻¹ in ZMod (p^2)
  have hpair : ∀ t ∈ Finset.Icc 1 (p - 1),
      (t : ZMod (p ^ 2))⁻¹ + ((p - t : ℕ) : ZMod (p ^ 2))⁻¹ =
        (p : ZMod (p ^ 2)) * ((t : ZMod (p ^ 2))⁻¹ * ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) := by
    intro t ht
    rw [Finset.mem_Icc] at ht
    have ht_inv := mul_inv_natCast_zmod_pow (k := 2) hp ht.1 (by omega)
    have hpt_inv := mul_inv_natCast_zmod_pow (k := 2) hp (t := p - t) (by omega) (by omega)
    have hsum : (t : ZMod (p ^ 2)) + ((p - t : ℕ) : ZMod (p ^ 2)) = (p : ZMod (p ^ 2)) := by
      rw [← Nat.cast_add, Nat.add_sub_of_le (by omega)]
    calc (t : ZMod (p ^ 2))⁻¹ + ((p - t : ℕ) : ZMod (p ^ 2))⁻¹
        = (t : ZMod (p ^ 2))⁻¹ * ((p - t : ℕ) : ZMod (p ^ 2)) * ((p - t : ℕ) : ZMod (p ^ 2))⁻¹ +
          (t : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))⁻¹ * ((p - t : ℕ) : ZMod (p ^ 2))⁻¹ := by
            rw [mul_assoc, hpt_inv, mul_one, ht_inv, one_mul]
      _ = ((t : ZMod (p ^ 2)) + ((p - t : ℕ) : ZMod (p ^ 2))) *
            ((t : ZMod (p ^ 2))⁻¹ * ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) := by ring
      _ = (p : ZMod (p ^ 2)) * ((t : ZMod (p ^ 2))⁻¹ * ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) := by
            rw [hsum]
  rw [Finset.sum_congr rfl hpair, ← Finset.mul_sum] at hdouble
  -- In ZMod (p^2), p * S = 0 iff castHom(S) = 0 in ZMod p!
  set S : ZMod (p ^ 2) := ∑ t ∈ Finset.Icc 1 (p - 1),
    (t : ZMod (p ^ 2))⁻¹ * ((p - t : ℕ) : ZMod (p ^ 2))⁻¹
  have hcast_S : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) S = -harm2 p (p - 1) := by
    unfold harm2
    rw [map_sum, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl ?_
    intro t ht
    rw [Finset.mem_Icc] at ht
    rw [map_mul]
    have ht_c : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (t : ZMod (p ^ 2))⁻¹ =
        (t : ZMod p)⁻¹ := by
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
        (mul_inv_natCast_zmod_pow (k := 2) hp ht.1 (by omega))
      simp only [map_mul, map_natCast, map_one] at h1
      have h2 : (t : ZMod p) * (t : ZMod p)⁻¹ = 1 := by
        have : Fact p.Prime := ⟨hp⟩
        exact mul_inv_cancel₀ (mt (ZMod.natCast_eq_zero_iff t p).mp
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      calc ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (t : ZMod (p ^ 2))⁻¹
          = (t : ZMod p)⁻¹ * ((t : ZMod p) *
              ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (t : ZMod (p ^ 2))⁻¹) := by
              rw [← mul_assoc, mul_comm (t : ZMod p)⁻¹, h2, one_mul]
        _ = (t : ZMod p)⁻¹ := by rw [h1, mul_one]
    have hpt_c : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        ((p - t : ℕ) : ZMod (p ^ 2))⁻¹ = -(t : ZMod p)⁻¹ := by
      have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
        (mul_inv_natCast_zmod_pow (k := 2) hp (t := p - t) (by omega) (by omega))
      simp only [map_mul, map_natCast, map_one] at h1
      have hpt_eq : ((p - t : ℕ) : ZMod p) = -(t : ZMod p) := by
        have : (t : ZMod p) + ((p - t : ℕ) : ZMod p) = 0 := by
          rw [← Nat.cast_add, Nat.add_sub_of_le (by omega), ZMod.natCast_self]
        linear_combination this
      rw [hpt_eq] at h1
      have h2 : (t : ZMod p) * (t : ZMod p)⁻¹ = 1 := by
        have : Fact p.Prime := ⟨hp⟩
        exact mul_inv_cancel₀ (mt (ZMod.natCast_eq_zero_iff t p).mp
          (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
      calc ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((p - t : ℕ) : ZMod (p ^ 2))⁻¹
          = -(t : ZMod p)⁻¹ * (-(t : ZMod p) *
              ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) := by
              linear_combination -(ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
                ((p - t : ℕ) : ZMod (p ^ 2))⁻¹) * h2
        _ = -(t : ZMod p)⁻¹ := by rw [h1, mul_one]
    rw [ht_c, hpt_c]; ring
  rw [harm2_p_sub_one_eq_zero hp hp5, neg_zero] at hcast_S
  -- From castHom S = 0, p ∣ S.val, so (p : ZMod (p^2)) * S = 0!
  have hpS : (p : ZMod (p ^ 2)) * S = 0 := by
    have hdvd : p ∣ S.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : (S.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) S := by
        conv_rhs => rw [← ZMod.natCast_zmod_val S]
        rw [map_natCast]
      rw [this, hcast_S]
    obtain ⟨q, hq⟩ := hdvd
    rw [← ZMod.natCast_zmod_val S, hq, Nat.cast_mul, ← mul_assoc, ← sq, ← Nat.cast_pow,
      ZMod.natCast_self, zero_mul]
  rw [hpS] at hdouble
  exact h2unit.mul_right_eq_zero.mp hdouble

lemma harm1_p_sub_one_eq_zero_mod_p {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    harm1 p (p - 1) = 0 := by
  have h := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
    (harm1_p_sub_one_eq_zero_mod_p2 hp hp5)
  rw [map_zero] at h
  rw [← h]
  unfold harm1
  rw [map_sum]
  refine Finset.sum_congr rfl ?_
  intro t ht
  rw [Finset.mem_Icc] at ht
  have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p))
    (mul_inv_natCast_zmod_pow (k := 2) hp ht.1 (by omega))
  simp only [map_mul, map_natCast, map_one] at h1
  have h2 : (t : ZMod p) * (t : ZMod p)⁻¹ = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    exact mul_inv_cancel₀ (mt (ZMod.natCast_eq_zero_iff t p).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) (by omega)))
  symm
  calc ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (t : ZMod (p ^ 2))⁻¹
      = (t : ZMod p)⁻¹ * ((t : ZMod p) *
          ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (t : ZMod (p ^ 2))⁻¹) := by
          rw [← mul_assoc, mul_comm (t : ZMod p)⁻¹, h2, one_mul]
    _ = (t : ZMod p)⁻¹ := by rw [h1, mul_one]

/-! ### Part 3: General quadratic expansion in `ZMod (p^3)` -/

/-- Exact expansion of $\prod_{i \in s} (1 + c \cdot p \cdot f(i))$ in `ZMod (p^3)` for odd $p$. -/
lemma prod_one_add_mul_p_mod_p3 {ι : Type*} [DecidableEq ι] {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (s : Finset ι) (c : ZMod (p ^ 3)) (f : ι → ZMod (p ^ 3)) :
    ∏ i ∈ s, (1 + c * (p : ZMod (p ^ 3)) * f i) =
      1 + c * (p : ZMod (p ^ 3)) * (∑ i ∈ s, f i) +
      (2 : ZMod (p ^ 3))⁻¹ * c ^ 2 * (p : ZMod (p ^ 3)) ^ 2 *
        ((∑ i ∈ s, f i) ^ 2 - ∑ i ∈ s, (f i) ^ 2) := by
  have hp3_zero : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have h2inv : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := by
    have hp2' := hp.two_le
    simpa using mul_inv_natCast_zmod_pow (p := p) (k := 3) (t := 2) hp (by omega) (by omega)
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, ih, Finset.sum_insert ha, Finset.sum_insert ha]
    set S1 := ∑ i ∈ s, f i
    set S2 := ∑ i ∈ s, (f i) ^ 2
    linear_combination
      (c ^ 3 * f a * (2 : ZMod (p ^ 3))⁻¹ * (S1 ^ 2 - S2)) * hp3_zero -
      (c ^ 2 * (p : ZMod (p ^ 3)) ^ 2 * f a * S1) * h2inv

/-- Lift a `ZMod (p^2)` equality to `(p : ZMod (p^3)) * x = (p : ZMod (p^3)) * y`. -/
lemma p_mul_eq_of_cast_p2 {p : ℕ} (hp : p.Prime) (x y : ZMod (p ^ 3))
    (h : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) x =
         ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) y) :
    (p : ZMod (p ^ 3)) * x = (p : ZMod (p ^ 3)) * y := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have h0 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  have hdvd : p ^ 2 ∣ (x - y).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have : ((x - y).val : ZMod (p ^ 2)) =
        ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (x - y) := by
      conv_rhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [this, h0]
  obtain ⟨q, hq⟩ := hdvd
  have hdiff : (p : ZMod (p ^ 3)) * (x - y) = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), hq, Nat.cast_mul, Nat.cast_pow, ← mul_assoc,
      show (p : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) ^ 2 = (p ^ 3 : ℕ) by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  linear_combination hdiff

/-- Lift a `ZMod p` equality to `(p : ZMod (p^3))^2 * x = (p : ZMod (p^3))^2 * y`. -/
lemma p2_mul_eq_of_cast_p {p : ℕ} (hp : p.Prime) (x y : ZMod (p ^ 3))
    (h : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) x =
         ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) y) :
    (p : ZMod (p ^ 3)) ^ 2 * x = (p : ZMod (p ^ 3)) ^ 2 * y := by
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have h0 : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (x - y) = 0 := by
    rw [map_sub, h, sub_self]
  have hdvd : p ∣ (x - y).val := by
    rw [← ZMod.natCast_eq_zero_iff]
    have : ((x - y).val : ZMod p) =
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (x - y) := by
      conv_rhs => rw [← ZMod.natCast_zmod_val (x - y)]
      rw [map_natCast]
    rw [this, h0]
  obtain ⟨q, hq⟩ := hdvd
  have hdiff : (p : ZMod (p ^ 3)) ^ 2 * (x - y) = 0 := by
    rw [← ZMod.natCast_zmod_val (x - y), hq, Nat.cast_mul, ← mul_assoc,
      show (p : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) = (p ^ 3 : ℕ) by push_cast; ring,
      ZMod.natCast_self, zero_mul]
  linear_combination hdiff

/-- Helper: `castHom` commutes with `inv` on units `1 ≤ t < p`. -/
lemma castHom_inv_nat {p k m t : ℕ} (hp : p.Prime) (hkm : k ≤ m) (ht1 : 1 ≤ t) (ht2 : t < p) :
    ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k)) (t : ZMod (p ^ m))⁻¹ =
      (t : ZMod (p ^ k))⁻¹ := by
  have h1 := congrArg (ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k)))
    (mul_inv_natCast_zmod_pow (k := m) hp ht1 ht2)
  simp only [map_mul, map_natCast, map_one] at h1
  have h2 := mul_inv_natCast_zmod_pow (k := k) hp ht1 ht2
  calc ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k)) (t : ZMod (p ^ m))⁻¹
      = (t : ZMod (p ^ k))⁻¹ * ((t : ZMod (p ^ k)) *
          ZMod.castHom (pow_dvd_pow p hkm) (ZMod (p ^ k)) (t : ZMod (p ^ m))⁻¹) := by
          rw [← mul_assoc, mul_comm (t : ZMod (p ^ k))⁻¹, h2, one_mul]
    _ = (t : ZMod (p ^ k))⁻¹ := by rw [h1, mul_one]

/-- Helper: `castHom` from `ZMod (p ^ 3)` to `ZMod p` commutes with `inv` on units `1 ≤ t < p`. -/
lemma castHom_inv_nat_p {p t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (ht2 : t < p) :
    ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (t : ZMod (p ^ 3))⁻¹ =
      (t : ZMod p)⁻¹ := by
  have h1 := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p))
    (mul_inv_natCast_zmod_pow (k := 3) hp ht1 ht2)
  simp only [map_mul, map_natCast, map_one] at h1
  have h2 : (t : ZMod p) * (t : ZMod p)⁻¹ = 1 := by
    have : Fact p.Prime := ⟨hp⟩
    exact mul_inv_cancel₀ (mt (ZMod.natCast_eq_zero_iff t p).mp
      (Nat.not_dvd_of_pos_of_lt (by omega) ht2))
  calc ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (t : ZMod (p ^ 3))⁻¹
      = (t : ZMod p)⁻¹ * ((t : ZMod p) *
          ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (t : ZMod (p ^ 3))⁻¹) := by
          rw [← mul_assoc, mul_comm (t : ZMod p)⁻¹, h2, one_mul]
    _ = (t : ZMod p)⁻¹ := by rw [h1, mul_one]

/-- Key Wolstenholme product: for prime $p \ge 5$ and any $a \in \mathbb{N}$,
$\prod_{t=1}^{p-1} (a p + t) \equiv (p - 1)! \pmod{p^3}$. -/
lemma prod_shift_mod_p3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) (a : ℕ) :
    (∏ t ∈ Finset.Icc 1 (p - 1), ((a * p + t : ℕ) : ZMod (p ^ 3))) =
      ((Nat.factorial (p - 1) : ℕ) : ZMod (p ^ 3)) := by
  have hp2 : p ≠ 2 := by omega
  have hfac : (∏ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))) =
      ((Nat.factorial (p - 1) : ℕ) : ZMod (p ^ 3)) := by
    rw [← Nat.cast_prod]
    congr 1
    clear hp hp5 hp2 a
    induction (p - 1) with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
  rw [← hfac]
  have hfactor : (∏ t ∈ Finset.Icc 1 (p - 1), ((a * p + t : ℕ) : ZMod (p ^ 3))) =
      (∏ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))) *
      (∏ t ∈ Finset.Icc 1 (p - 1), (1 + (a : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * (t : ZMod (p ^ 3))⁻¹)) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl ?_
    intro t ht
    rw [Finset.mem_Icc] at ht
    have hinv := mul_inv_natCast_zmod_pow (k := 3) hp ht.1 (by omega)
    push_cast
    linear_combination -(a : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * hinv
  rw [hfactor]
  suffices h1 : (∏ t ∈ Finset.Icc 1 (p - 1),
      (1 + (a : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * (t : ZMod (p ^ 3))⁻¹)) = 1 by
    rw [h1, mul_one]
  rw [prod_one_add_mul_p_mod_p3 hp hp2]
  have hS1_p2 : ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2))
      (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))⁻¹) = 0 := by
    rw [map_sum]
    have heq : (∑ t ∈ Finset.Icc 1 (p - 1),
        ZMod.castHom (pow_dvd_pow p (by decide : 2 ≤ 3)) (ZMod (p ^ 2)) (t : ZMod (p ^ 3))⁻¹) =
        harm1 (p ^ 2) (p - 1) := by
      unfold harm1
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      exact castHom_inv_nat hp (by decide : 2 ≤ 3) ht.1 (by omega)
    rw [heq, harm1_p_sub_one_eq_zero_mod_p2 hp hp5]
  have hpS1 : (p : ZMod (p ^ 3)) * (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))⁻¹) = 0 := by
    have := p_mul_eq_of_cast_p2 hp (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))⁻¹) 0 (by rw [map_zero]; exact hS1_p2)
    simpa using this
  have hS1_p : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
      (∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))⁻¹) = 0 := by
    rw [map_sum]
    have heq : (∑ t ∈ Finset.Icc 1 (p - 1),
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (t : ZMod (p ^ 3))⁻¹) =
        harm1 p (p - 1) := by
      unfold harm1
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      exact castHom_inv_nat_p hp ht.1 (by omega)
    rw [heq, harm1_p_sub_one_eq_zero_mod_p hp hp5]
  have hS2_p : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p)
      (∑ t ∈ Finset.Icc 1 (p - 1), ((t : ZMod (p ^ 3))⁻¹) ^ 2) = 0 := by
    rw [map_sum]
    have heq : (∑ t ∈ Finset.Icc 1 (p - 1),
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (((t : ZMod (p ^ 3))⁻¹) ^ 2)) =
        harm2 p (p - 1) := by
      unfold harm2
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      rw [map_pow]
      exact congrArg (· ^ 2) (castHom_inv_nat_p hp ht.1 (by omega))
    rw [heq, harm2_p_sub_one_eq_zero hp hp5]
  have hp2S : (p : ZMod (p ^ 3)) ^ 2 *
      ((∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))⁻¹) ^ 2 -
       ∑ t ∈ Finset.Icc 1 (p - 1), ((t : ZMod (p ^ 3))⁻¹) ^ 2) = 0 := by
    have := p2_mul_eq_of_cast_p hp
      ((∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod (p ^ 3))⁻¹) ^ 2 -
       ∑ t ∈ Finset.Icc 1 (p - 1), ((t : ZMod (p ^ 3))⁻¹) ^ 2) 0
      (by rw [map_sub, map_pow, hS1_p, hS2_p, map_zero]; ring)
    simpa using this
  linear_combination (a : ZMod (p ^ 3)) * hpS1 + (2 : ZMod (p ^ 3))⁻¹ * (a : ZMod (p ^ 3)) ^ 2 * hp2S

/-! ### Part 4: $\binom{2jp}{jp} \equiv \binom{2j}{j} \pmod{p^3}$ and $\binom{2p^2}{p^2} \equiv 2 \pmod{p^3}$ -/

/-- Factorial block decomposition: $(m p)! = m! \cdot p^m \cdot \prod_{a=0}^{m-1} \prod_{t=1}^{p-1} (a p + t)$. -/
lemma factorial_mul_prime (p m : ℕ) (hp : 0 < p) :
    (m * p).factorial =
      m.factorial * p ^ m * ∏ a ∈ Finset.range m, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    have hstep : ((m + 1) * p).factorial =
        (m * p).factorial * ((m + 1) * p) * ∏ t ∈ Finset.Icc 1 (p - 1), (m * p + t) := by
      have h1 : (m + 1) * p = m * p + (p - 1) + 1 := by
        cases p with
        | zero => omega
        | succ q => simp only [Nat.add_sub_cancel]; ring
      have hprod : ∀ r : ℕ, (m * p + r).factorial =
          (m * p).factorial * ∏ t ∈ Finset.Icc 1 r, (m * p + t) := by
        intro r
        induction r with
        | zero => simp
        | succ r ihr =>
          rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ihr, ← add_assoc,
            Nat.factorial_succ, mul_comm]
      rw [h1, Nat.factorial_succ, hprod (p - 1), ← h1]
      ring
    rw [hstep, ih]
    ring

lemma isUnit_factorial_zmod_pow {p k m : ℕ} (hp : p.Prime) (hm : m < p) :
    IsUnit ((m.factorial : ℕ) : ZMod (p ^ k)) := by
  have hndvd : ¬ p ∣ m.factorial := by
    induction m with
    | zero => simpa using hp.not_dvd_one
    | succ m ih =>
      rw [Nat.factorial_succ]
      intro hdvd
      rcases hp.dvd_mul.mp hdvd with h1 | h2
      · exact Nat.not_dvd_of_pos_of_lt (Nat.succ_pos m) hm h1
      · exact ih (by omega) h2
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr hndvd).symm).pow_right k

/-- For prime $p \ge 5$ and $j \le (p - 1) / 2$, $\binom{2jp}{jp} \equiv \binom{2j}{j} \pmod{p^3}$. -/
lemma centralBinom_mul_prime_mod_p3 {p j : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : j ≤ (p - 1) / 2) :
    ((Nat.choose (2 * j * p) (j * p) : ℕ) : ZMod (p ^ 3)) =
      ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) := by
  have h1 : Nat.choose (2 * j * p) (j * p) * ((j * p).factorial) ^ 2 = (2 * j * p).factorial := by
    have h2jp : 2 * j * p = j * p + j * p := by ring
    have := Nat.choose_mul_factorial_mul_factorial (show j * p ≤ 2 * j * p by omega)
    rw [show 2 * j * p - j * p = j * p by omega] at this
    simpa [sq, mul_assoc] using this
  have h2 : Nat.choose (2 * j) j * (j.factorial) ^ 2 = (2 * j).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show j ≤ 2 * j by omega)
    rw [show 2 * j - j = j by omega] at this
    simpa [sq, mul_assoc] using this
  rw [factorial_mul_prime p j hp.pos, factorial_mul_prime p (2 * j) hp.pos] at h1
  -- Cancel p^(2j) in ℕ first!
  have hp2j_pos : 0 < p ^ (2 * j) := pow_pos hp.pos _
  have hcancel :
      Nat.choose (2 * j * p) (j * p) * (j.factorial) ^ 2 *
        (∏ a ∈ Finset.range j, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) ^ 2 =
      (2 * j).factorial *
        ∏ a ∈ Finset.range (2 * j), ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t) := by
    apply Nat.eq_of_mul_eq_mul_left hp2j_pos
    have hpow : (p ^ j) ^ 2 = p ^ (2 * j) := by rw [← pow_mul, mul_comm]
    calc p ^ (2 * j) * (Nat.choose (2 * j * p) (j * p) * j.factorial ^ 2 *
            (∏ a ∈ Finset.range j, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) ^ 2)
        = Nat.choose (2 * j * p) (j * p) *
            (j.factorial * p ^ j * ∏ a ∈ Finset.range j, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) ^ 2 := by
            rw [mul_pow, mul_pow, hpow]; ring
      _ = (2 * j).factorial * p ^ (2 * j) *
            ∏ a ∈ Finset.range (2 * j), ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t) := h1
      _ = p ^ (2 * j) * ((2 * j).factorial *
            ∏ a ∈ Finset.range (2 * j), ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) := by ring
  have hz := congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) hcancel
  push_cast at hz
  have hprod_eval : ∀ m : ℕ,
      (∏ a ∈ Finset.range m, ∏ t ∈ Finset.Icc 1 (p - 1), ((a : ZMod (p ^ 3)) * p + t)) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ m := by
    intro m
    calc (∏ a ∈ Finset.range m, ∏ t ∈ Finset.Icc 1 (p - 1), ((a : ZMod (p ^ 3)) * p + t))
        = ∏ a ∈ Finset.range m, (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) := by
            refine Finset.prod_congr rfl fun a _ => ?_
            have := prod_shift_mod_p3 hp hp5 a
            simpa only [Nat.cast_add, Nat.cast_mul] using this
      _ = (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ m := by
            rw [Finset.prod_const, Finset.card_range]
  rw [hprod_eval j, hprod_eval (2 * j), ← h2] at hz
  push_cast at hz
  rw [← pow_mul, mul_comm j 2] at hz
  have hu1 : IsUnit ((((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * j)) :=
    (isUnit_factorial_zmod_pow hp (by omega)).pow _
  have hu2 : IsUnit (((j.factorial : ℕ) : ZMod (p ^ 3)) ^ 2) :=
    (isUnit_factorial_zmod_pow hp (by omega)).pow _
  have hz1 : ((Nat.choose (2 * j * p) (j * p) : ℕ) : ZMod (p ^ 3)) * ((j.factorial : ℕ) : ZMod (p ^ 3)) ^ 2 =
      ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) * ((j.factorial : ℕ) : ZMod (p ^ 3)) ^ 2 :=
    hu1.mul_right_cancel (by linear_combination hz)
  exact hu2.mul_right_cancel hz1

/-- For prime $p \ge 5$, $\binom{2p^2}{p^2} \equiv 2 \pmod{p^3}$. -/
lemma centralBinom_sq_prime_mod_p3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p) :
    ((Nat.choose (2 * p ^ 2) (p ^ 2) : ℕ) : ZMod (p ^ 3)) = 2 := by
  -- Use C(2*p^2, p^2) * (p^2)!^2 = (2*p^2)! and decompose (2*p^2)! and (p^2)! twice by factorial_mul_prime!
  have h1 : Nat.choose (2 * p ^ 2) (p ^ 2) * ((p ^ 2).factorial) ^ 2 = (2 * p ^ 2).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show p ^ 2 ≤ 2 * p ^ 2 by omega)
    rw [show 2 * p ^ 2 - p ^ 2 = p ^ 2 by omega] at this
    simpa [sq, mul_assoc] using this
  have hp2_eq : p ^ 2 = p * p := sq p
  have h2p2_eq : 2 * p ^ 2 = (2 * p) * p := by ring
  rw [h2p2_eq, hp2_eq, factorial_mul_prime p p hp.pos, factorial_mul_prime p (2 * p) hp.pos] at h1
  -- Also expand p! = 1! * p^1 * prod_{t=1}^{p-1} t and (2p)! = 2! * p^2 * prod_{a=0}^1 prod_{t=1}^{p-1} (a*p+t)
  have hfp : p.factorial = 1 * p * ∏ t ∈ Finset.Icc 1 (p - 1), (0 * p + t) := by
    have := factorial_mul_prime p 1 hp.pos
    simpa using this
  have hf2p : (2 * p).factorial = 2 * p ^ 2 * ∏ a ∈ Finset.range 2, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t) := by
    have := factorial_mul_prime p 2 hp.pos
    simpa using this
  rw [hfp, hf2p] at h1
  -- Cancel p^(2p + 2) in ℕ!
  have hpow_pos : 0 < p ^ (2 * p + 2) := pow_pos hp.pos _
  have hcancel :
      Nat.choose (2 * p ^ 2) (p ^ 2) *
        (∏ t ∈ Finset.Icc 1 (p - 1), (0 * p + t)) ^ 2 *
        (∏ a ∈ Finset.range p, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) ^ 2 =
      2 * (∏ a ∈ Finset.range 2, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) *
        (∏ a ∈ Finset.range (2 * p), ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) := by
    apply Nat.eq_of_mul_eq_mul_left hpow_pos
    have hp_id : p ^ (2 * p + 2) = p ^ 2 * (p ^ p) ^ 2 := by
      rw [← pow_mul, ← pow_add]; congr 1; ring
    have hp_id2 : p ^ (2 * p + 2) = p ^ 2 * p ^ (2 * p) := by
      rw [← pow_add]; congr 1; ring
    calc p ^ (2 * p + 2) * (Nat.choose (2 * p ^ 2) (p ^ 2) *
            (∏ t ∈ Finset.Icc 1 (p - 1), (0 * p + t)) ^ 2 *
            (∏ a ∈ Finset.range p, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) ^ 2)
        = Nat.choose (2 * p ^ 2) (p ^ 2) *
            (1 * p * (∏ t ∈ Finset.Icc 1 (p - 1), (0 * p + t)) * p ^ p *
              ∏ a ∈ Finset.range p, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) ^ 2 := by
            rw [hp_id]; ring
      _ = 2 * p ^ 2 * (∏ a ∈ Finset.range 2, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) *
            p ^ (2 * p) * ∏ a ∈ Finset.range (2 * p), ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t) := by
            simpa [hp2_eq, h2p2_eq, mul_assoc] using h1
      _ = p ^ (2 * p + 2) * (2 * (∏ a ∈ Finset.range 2, ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) *
            ∏ a ∈ Finset.range (2 * p), ∏ t ∈ Finset.Icc 1 (p - 1), (a * p + t)) := by
            rw [hp_id2]; ring
  have hz := congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) hcancel
  push_cast at hz
  have hprod_eval : ∀ m : ℕ,
      (∏ a ∈ Finset.range m, ∏ t ∈ Finset.Icc 1 (p - 1), ((a : ZMod (p ^ 3)) * p + t)) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ m := by
    intro m
    calc (∏ a ∈ Finset.range m, ∏ t ∈ Finset.Icc 1 (p - 1), ((a : ZMod (p ^ 3)) * p + t))
        = ∏ a ∈ Finset.range m, (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) := by
            refine Finset.prod_congr rfl fun a _ => ?_
            have := prod_shift_mod_p3 hp hp5 a
            simpa only [Nat.cast_add, Nat.cast_mul] using this
      _ = (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ m := by
            rw [Finset.prod_const, Finset.card_range]
  have h0_eval : (∏ t ∈ Finset.Icc 1 (p - 1), ((0 : ZMod (p ^ 3)) * p + t)) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) := by
    have := prod_shift_mod_p3 hp hp5 0
    simpa only [Nat.cast_add, Nat.cast_mul, Nat.cast_zero] using this
  rw [h0_eval, hprod_eval p, hprod_eval 2, hprod_eval (2 * p)] at hz
  have hu : IsUnit ((((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * p + 2)) :=
    (isUnit_factorial_zmod_pow hp (by omega)).pow _
  apply hu.mul_right_cancel
  have hexp : (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * p + 2) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ 2 *
      ((((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ p) ^ 2 := by
    rw [← pow_mul, ← pow_add]; congr 1; ring
  have hexp2 : (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * p + 2) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ 2 *
      (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * p) := by
    rw [← pow_add]; congr 1; ring
  calc ((Nat.choose (2 * p ^ 2) (p ^ 2) : ℕ) : ZMod (p ^ 3)) *
          (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * p + 2)
      = ((Nat.choose (2 * p ^ 2) (p ^ 2) : ℕ) : ZMod (p ^ 3)) *
          (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ 2 *
          ((((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ p) ^ 2 := by rw [hexp]; ring
    _ = 2 * (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ 2 *
          (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * p) := hz
    _ = 2 * (((p - 1).factorial : ℕ) : ZMod (p ^ 3)) ^ (2 * p + 2) := by rw [hexp2]; ring

/-! ### Part 5: Exact $\bmod p^3$ Taylor expansion of $\binom{2(jp+r)}{jp+r}^3$ -/

lemma factorial_add_eq (a r : ℕ) :
    (a + r).factorial = a.factorial * ∏ t ∈ Finset.Icc 1 r, (a + t) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih, ← add_assoc,
      Nat.factorial_succ, mul_comm]

/-- Exact expansion of $\binom{2(jp+r)}{jp+r}^3$ in `ZMod (p^3)` for $0 \le j, r \le (p - 1)/2$. -/
lemma centralBinom_cube_mod_p3 {p j r : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hj : j ≤ (p - 1) / 2) (hr : r ≤ (p - 1) / 2) :
    ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) ^ 3 =
      ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3 *
      ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
      (1 + 6 * (j : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r) +
        (j : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) ^ 2 *
          (18 * (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r) ^ 2 +
            3 * (harm2 (p ^ 3) r - 2 * harm2 (p ^ 3) (2 * r)))) := by
  have hp2 : p ≠ 2 := by omega
  have hp3_zero : (p : ZMod (p ^ 3)) ^ 3 = 0 := by
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have h2inv : (2 : ZMod (p ^ 3)) * (2 : ZMod (p ^ 3))⁻¹ = 1 := by
    simpa using mul_inv_natCast_zmod_pow (p := p) (k := 3) (t := 2) hp (by omega) (by omega)
  -- Step 1: exact ℕ identity linking C(2(jp+r), jp+r) to C(2jp, jp) * C(2r, r)
  have hnat :
      Nat.choose (2 * (j * p + r)) (j * p + r) * (2 * r).factorial *
        (∏ t ∈ Finset.Icc 1 r, (j * p + t)) ^ 2 =
      Nat.choose (2 * j * p) (j * p) * Nat.choose (2 * r) r * (r.factorial) ^ 2 *
        ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t) := by
    have hA : Nat.choose (2 * (j * p + r)) (j * p + r) * ((j * p + r).factorial) ^ 2 =
        (2 * (j * p + r)).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show j * p + r ≤ 2 * (j * p + r) by omega)
      rw [show 2 * (j * p + r) - (j * p + r) = j * p + r by omega] at this
      simpa [sq, mul_assoc] using this
    have hB : Nat.choose (2 * j * p) (j * p) * ((j * p).factorial) ^ 2 = (2 * j * p).factorial := by
      have h2jp : 2 * j * p = j * p + j * p := by ring
      have := Nat.choose_mul_factorial_mul_factorial (show j * p ≤ 2 * j * p by omega)
      rw [show 2 * j * p - j * p = j * p by omega] at this
      simpa [sq, mul_assoc] using this
    have hC : Nat.choose (2 * r) r * (r.factorial) ^ 2 = (2 * r).factorial := by
      have := Nat.choose_mul_factorial_mul_factorial (show r ≤ 2 * r by omega)
      rw [show 2 * r - r = r by omega] at this
      simpa [sq, mul_assoc] using this
    have h2eq : 2 * (j * p + r) = 2 * j * p + 2 * r := by ring
    rw [h2eq, factorial_add_eq (2 * j * p) (2 * r), factorial_add_eq (j * p) r] at hA
    have hpos2 : 0 < ((j * p).factorial) ^ 2 := pow_pos (Nat.factorial_pos _) 2
    have hlhs : ((j * p).factorial) ^ 2 * (Nat.choose (2 * (j * p + r)) (j * p + r) *
        (2 * r).factorial * (∏ t ∈ Finset.Icc 1 r, (j * p + t)) ^ 2) =
        (2 * j * p).factorial * (2 * r).factorial * ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t) := by
      rw [h2eq]
      calc ((j * p).factorial) ^ 2 * (Nat.choose (2 * j * p + 2 * r) (j * p + r) *
              (2 * r).factorial * (∏ t ∈ Finset.Icc 1 r, (j * p + t)) ^ 2)
          = (Nat.choose (2 * j * p + 2 * r) (j * p + r) *
              ((j * p).factorial * ∏ t ∈ Finset.Icc 1 r, (j * p + t)) ^ 2) * (2 * r).factorial := by ring
        _ = ((2 * j * p).factorial * ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t)) *
              (2 * r).factorial := by rw [hA]
        _ = (2 * j * p).factorial * (2 * r).factorial *
              ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t) := by ring
    have hrhs : ((j * p).factorial) ^ 2 * (Nat.choose (2 * j * p) (j * p) * Nat.choose (2 * r) r *
        (r.factorial) ^ 2 * ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t)) =
        (2 * j * p).factorial * (2 * r).factorial * ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t) := by
      calc ((j * p).factorial) ^ 2 * (Nat.choose (2 * j * p) (j * p) * Nat.choose (2 * r) r *
              (r.factorial) ^ 2 * ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t))
          = (Nat.choose (2 * j * p) (j * p) * ((j * p).factorial) ^ 2) *
              (Nat.choose (2 * r) r * (r.factorial) ^ 2) *
              ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t) := by ring
        _ = (2 * j * p).factorial * (2 * r).factorial *
              ∏ t ∈ Finset.Icc 1 (2 * r), (2 * j * p + t) := by rw [hB, hC]
    exact Nat.eq_of_mul_eq_mul_left hpos2 (hlhs.trans hrhs.symm)
  -- Step 2: factor out (2r)! and (r!)^2 in ZMod (p^3)
  have hfac_prod : ∀ m : ℕ, (∏ t ∈ Finset.Icc 1 m, (t : ZMod (p ^ 3))) =
      ((m.factorial : ℕ) : ZMod (p ^ 3)) := by
    intro m; rw [← Nat.cast_prod]; congr 1
    induction m with
    | zero => simp
    | succ m ih => rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]
  have hprod_factor : ∀ (c : ℕ) (m : ℕ), m < p →
      (∏ t ∈ Finset.Icc 1 m, ((c * p + t : ℕ) : ZMod (p ^ 3))) =
        ((m.factorial : ℕ) : ZMod (p ^ 3)) *
        ∏ t ∈ Finset.Icc 1 m, (1 + (c : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * (t : ZMod (p ^ 3))⁻¹) := by
    intro c m hm
    rw [← hfac_prod m, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun t ht => ?_
    rw [Finset.mem_Icc] at ht
    have hinv := mul_inv_natCast_zmod_pow (k := 3) hp ht.1 (by omega)
    push_cast
    linear_combination -(c : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * hinv
  have hz := congrArg (fun n : ℕ => (n : ZMod (p ^ 3))) hnat
  push_cast at hz
  have hPF1 := hprod_factor j r (by omega)
  have hPF2 := hprod_factor (2 * j) (2 * r) (by omega)
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat] at hPF1 hPF2
  rw [hPF1, hPF2, centralBinom_mul_prime_mod_p3 hp hp5 hj] at hz
  -- Cancel (2r)! * (r!)^2 (a unit in ZMod (p^3) since 2r < p!)
  have hu : IsUnit (((2 * r).factorial : ZMod (p ^ 3)) * ((r.factorial : ZMod (p ^ 3))) ^ 2) :=
    (isUnit_factorial_zmod_pow hp (by omega)).mul ((isUnit_factorial_zmod_pow hp (by omega)).pow 2)
  set P1 : ZMod (p ^ 3) :=
    ∏ t ∈ Finset.Icc 1 r, (1 + (j : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * (t : ZMod (p ^ 3))⁻¹)
  set P2 : ZMod (p ^ 3) :=
    ∏ t ∈ Finset.Icc 1 (2 * r), (1 + (2 * (j : ZMod (p ^ 3))) * (p : ZMod (p ^ 3)) * (t : ZMod (p ^ 3))⁻¹)
  have hrel : ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) * P1 ^ 2 =
      ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) * ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) * P2 := by
    apply hu.mul_right_cancel
    linear_combination hz
  -- Expand P1 and P2 via prod_one_add_mul_p_mod_p3!
  have hP1 : P1 = 1 + (j : ZMod (p ^ 3)) * (p : ZMod (p ^ 3)) * harm1 (p ^ 3) r +
      (2 : ZMod (p ^ 3))⁻¹ * (j : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) ^ 2 *
        (harm1 (p ^ 3) r ^ 2 - harm2 (p ^ 3) r) := by
    simpa [P1, harm1, harm2] using
      prod_one_add_mul_p_mod_p3 hp hp2 (Finset.Icc 1 r) (j : ZMod (p ^ 3)) (fun t => (t : ZMod (p ^ 3))⁻¹)
  have hP2 : P2 = 1 + (2 * (j : ZMod (p ^ 3))) * (p : ZMod (p ^ 3)) * harm1 (p ^ 3) (2 * r) +
      (2 : ZMod (p ^ 3))⁻¹ * (2 * (j : ZMod (p ^ 3))) ^ 2 * (p : ZMod (p ^ 3)) ^ 2 *
        (harm1 (p ^ 3) (2 * r) ^ 2 - harm2 (p ^ 3) (2 * r)) := by
    simpa [P2, harm1, harm2] using
      prod_one_add_mul_p_mod_p3 hp hp2 (Finset.Icc 1 (2 * r)) (2 * (j : ZMod (p ^ 3))) (fun t => (t : ZMod (p ^ 3))⁻¹)
  -- Cube hrel: C(2(jp+r),jp+r)^3 * P1^6 = C(2j,j)^3 * C(2r,r)^3 * P2^3, and multiply by (P1^6)⁻¹!
  -- Even simpler: let E be the target RHS factor, and show E * P1^6 = P2^3 in ZMod (p^3), and P1 is a unit!
  set A1 := harm1 (p ^ 3) r
  set A2 := harm1 (p ^ 3) (2 * r)
  set B1 := harm2 (p ^ 3) r
  set B2 := harm2 (p ^ 3) (2 * r)
  set jp : ZMod (p ^ 3) := (j : ZMod (p ^ 3)) * (p : ZMod (p ^ 3))
  set E : ZMod (p ^ 3) :=
    1 + 6 * jp * (A2 - A1) + jp ^ 2 * (18 * (A2 - A1) ^ 2 + 3 * (B1 - 2 * B2))
  have hjp3 : jp ^ 3 = 0 := by simp only [jp, mul_pow, hp3_zero, mul_zero]
  have hP1' : P1 = 1 + jp * A1 + (2 : ZMod (p ^ 3))⁻¹ * jp ^ 2 * (A1 ^ 2 - B1) := by
    rw [hP1]; simp only [jp]; ring
  have hP2' : P2 = 1 + 2 * jp * A2 + 2 * jp ^ 2 * (A2 ^ 2 - B2) := by
    rw [hP2]
    have h22 : (2 : ZMod (p ^ 3))⁻¹ * 4 = 2 := by linear_combination 2 * h2inv
    simp only [jp]
    linear_combination (j : ZMod (p ^ 3)) ^ 2 * (p : ZMod (p ^ 3)) ^ 2 * (A2 ^ 2 - B2) * h22
  have hEP : E * P1 ^ 6 = P2 ^ 3 := by
    rw [hP1', hP2']
    -- Expand E * P1^6 - P2^3: every term of degree >= 3 in jp vanishes by hjp3, and degree 0,1,2 match!
    have hP1_6 : (1 + jp * A1 + (2 : ZMod (p ^ 3))⁻¹ * jp ^ 2 * (A1 ^ 2 - B1)) ^ 6 =
        1 + 6 * jp * A1 + jp ^ 2 * (18 * A1 ^ 2 - 3 * B1) := by
      have hsq2 : (1 + jp * A1 + (2 : ZMod (p ^ 3))⁻¹ * jp ^ 2 * (A1 ^ 2 - B1)) ^ 2 =
          1 + 2 * jp * A1 + jp ^ 2 * (2 * A1 ^ 2 - B1) := by
        calc (1 + jp * A1 + (2 : ZMod (p ^ 3))⁻¹ * jp ^ 2 * (A1 ^ 2 - B1)) ^ 2
            = 1 + 2 * jp * A1 + jp ^ 2 * A1 ^ 2 +
              (2 * (2 : ZMod (p ^ 3))⁻¹) * jp ^ 2 * (A1 ^ 2 - B1) +
              (2 * (2 : ZMod (p ^ 3))⁻¹ * A1 * (A1 ^ 2 - B1) +
                (2 : ZMod (p ^ 3))⁻¹ ^ 2 * (A1 ^ 2 - B1) ^ 2 * jp) * jp ^ 3 := by ring
          _ = 1 + 2 * jp * A1 + jp ^ 2 * (2 * A1 ^ 2 - B1) := by
              rw [h2inv, hjp3]; ring
      rw [show (6 : ℕ) = 2 * 3 by rfl, pow_mul, hsq2]
      calc (1 + 2 * jp * A1 + jp ^ 2 * (2 * A1 ^ 2 - B1)) ^ 3
          = 1 + 6 * jp * A1 + jp ^ 2 * (18 * A1 ^ 2 - 3 * B1) +
            (8 * A1 ^ 3 + 12 * A1 * (2 * A1 ^ 2 - B1) +
              (6 * A1 * (2 * A1 ^ 2 - B1) * 2 * A1 + 3 * (2 * A1 ^ 2 - B1) ^ 2) * jp +
              6 * A1 * (2 * A1 ^ 2 - B1) ^ 2 * jp ^ 2 +
              (2 * A1 ^ 2 - B1) ^ 3 * jp ^ 3) * jp ^ 3 := by ring
        _ = 1 + 6 * jp * A1 + jp ^ 2 * (18 * A1 ^ 2 - 3 * B1) := by rw [hjp3]; ring
    have hP2_3 : (1 + 2 * jp * A2 + 2 * jp ^ 2 * (A2 ^ 2 - B2)) ^ 3 =
        1 + 6 * jp * A2 + jp ^ 2 * (18 * A2 ^ 2 - 6 * B2) := by
      calc (1 + 2 * jp * A2 + 2 * jp ^ 2 * (A2 ^ 2 - B2)) ^ 3
          = 1 + 6 * jp * A2 + jp ^ 2 * (18 * A2 ^ 2 - 6 * B2) +
            (8 * A2 ^ 3 + 24 * A2 * (A2 ^ 2 - B2) +
              (24 * A2 ^ 2 * (A2 ^ 2 - B2) + 12 * (A2 ^ 2 - B2) ^ 2) * jp +
              24 * A2 * (A2 ^ 2 - B2) ^ 2 * jp ^ 2 +
              8 * (A2 ^ 2 - B2) ^ 3 * jp ^ 3) * jp ^ 3 := by ring
        _ = 1 + 6 * jp * A2 + jp ^ 2 * (18 * A2 ^ 2 - 6 * B2) := by rw [hjp3]; ring
    rw [hP1_6, hP2_3]
    simp only [E]
    calc (1 + 6 * jp * (A2 - A1) + jp ^ 2 * (18 * (A2 - A1) ^ 2 + 3 * (B1 - 2 * B2))) *
          (1 + 6 * jp * A1 + jp ^ 2 * (18 * A1 ^ 2 - 3 * B1))
        = 1 + 6 * jp * A2 + jp ^ 2 * (18 * A2 ^ 2 - 6 * B2) +
          (6 * (A2 - A1) * (18 * A1 ^ 2 - 3 * B1) +
            6 * A1 * (18 * (A2 - A1) ^ 2 + 3 * (B1 - 2 * B2)) +
            (18 * (A2 - A1) ^ 2 + 3 * (B1 - 2 * B2)) * (18 * A1 ^ 2 - 3 * B1) * jp) * jp ^ 3 := by ring
      _ = 1 + 6 * jp * A2 + jp ^ 2 * (18 * A2 ^ 2 - 6 * B2) := by rw [hjp3]; ring
  -- P1 is a unit since P1 = 1 + jp * (...) and (jp * ...)^3 = 0!
  have hP1_unit : IsUnit P1 := by
    set u := jp * A1 + (2 : ZMod (p ^ 3))⁻¹ * jp ^ 2 * (A1 ^ 2 - B1)
    have hu3 : u ^ 3 = 0 := by
      have : u = jp * (A1 + (2 : ZMod (p ^ 3))⁻¹ * jp * (A1 ^ 2 - B1)) := by simp only [u]; ring
      rw [this, mul_pow, hjp3, zero_mul]
    exact isUnit_iff_exists_inv.mpr ⟨1 - u + u ^ 2, by rw [hP1']; linear_combination hu3⟩
  have hrel3 : ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) ^ 3 * P1 ^ 6 =
      ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3 *
      ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 * E * P1 ^ 6 := by
    calc ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) ^ 3 * P1 ^ 6
        = (((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) * P1 ^ 2) ^ 3 := by ring
      _ = (((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) *
            ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) * P2) ^ 3 := by rw [hrel]
      _ = ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3 *
            ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 * P2 ^ 3 := by ring
      _ = ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3 *
            ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 * E * P1 ^ 6 := by rw [← hEP]; ring
  have hres := (hP1_unit.pow 6).mul_right_cancel hrel3
  simpa only [E, jp, A1, A2, B1, B2, mul_pow, mul_assoc] using hres

/-! ### Part 6: Master reduction of `balaA (p * (p - 1))` and `balaA (p ^ 2)` mod `p^3` -/

/-- For prime $p \ge 5$, if $S_0(p) \equiv 0 \pmod{p^2}$, $S_1(p) = 0$ in `ZMod p`,
$T_1(p) = 0$ in `ZMod p`, and $S_2(p) \cdot C_r(p) = 1$ in `ZMod p`,
then `balaA (p * (p - 1)) ≡ p^2 [MOD p^3]`. -/
theorem balaA_p_mul_pred_mod_p3 {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hS0 : p ^ 2 ∣ halfS0 p)
    (hS1 : halfS1 p = 0)
    (hT1 : halfT1 p = 0)
    (hS2Cr : halfS2 p * halfCr p = 1) :
    balaA (p * (p - 1)) ≡ p ^ 2 [MOD p ^ 3] := by
  have hp2 : p ≠ 2 := by omega
  have : NeZero (p ^ 3) := ⟨pow_ne_zero 3 hp.ne_zero⟩
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rw [← ZMod.natCast_eq_natCast_iff]
  unfold balaA
  push_cast
  -- Step 1: Drop all k with k % p > (p-1)/2 or k / p > (p-1)/2 (they are 0 in ZMod (p^3))
  set m := (p - 1) / 2
  have h2m : 2 * m + 1 = p := by omega
  have hsplit : (∑ k ∈ Finset.range (p * (p - 1) + 1), ((Nat.choose (2 * k) k : ℕ) : ZMod (p ^ 3)) ^ 3) =
      ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) ^ 3 := by
    let f : ℕ × ℕ → ℕ := fun jr => jr.1 * p + jr.2
    let S := (Finset.range (m + 1) ×ˢ Finset.range (m + 1)).image f
    have hsub : S ⊆ Finset.range (p * (p - 1) + 1) := by
      intro k hk
      rw [Finset.mem_image] at hk
      obtain ⟨⟨j, r⟩, hjr, rfl⟩ := hk
      rw [Finset.mem_product, Finset.mem_range, Finset.mem_range] at hjr
      rw [Finset.mem_range]
      dsimp [f]
      have hp_pred : p * (p - 1) = 2 * m * p := by
        have h1 : p - 1 = 2 * m := by omega
        rw [h1]; ring
      nlinarith
    have hzero_out : ∀ k ∈ Finset.range (p * (p - 1) + 1), k ∉ S →
        ((Nat.choose (2 * k) k : ℕ) : ZMod (p ^ 3)) ^ 3 = 0 := by
      intro k hk hnotS
      rw [Finset.mem_range] at hk
      have hk_lt : k < p ^ 2 := by
        have h1 : p * (p - 1) + p = p ^ 2 := by
          rw [Nat.mul_sub_left_distrib, mul_one, ← sq]; exact Nat.sub_add_cancel (by nlinarith)
        omega
      have hdvd : p ∣ Nat.choose (2 * k) k := by
        by_cases hmod : m < k % p
        · exact p_dvd_centralBinom_of_mod_gt hp hp2 hmod
        · by_cases hdiv : m < k / p
          · exact p_dvd_centralBinom_of_div_gt hp hp2 hk_lt hdiv
          · exfalso
            apply hnotS
            rw [Finset.mem_image]
            refine ⟨(k / p, k % p), Finset.mem_product.mpr ⟨Finset.mem_range.mpr (by omega),
              Finset.mem_range.mpr (by omega)⟩, ?_⟩
            dsimp [f]
            rw [mul_comm]
            exact Nat.div_add_mod k p
      rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
      exact p3_dvd_cube_of_p_dvd hdvd
    rw [← Finset.sum_subset hsub hzero_out]
    rw [Finset.sum_image]
    · rw [Finset.sum_product]
    · intro ⟨j1, r1⟩ h1 ⟨j2, r2⟩ h2 heq
      rw [Finset.mem_coe, Finset.mem_product, Finset.mem_range, Finset.mem_range] at h1 h2
      dsimp [f] at heq
      have hr1 : r1 < p := by omega
      have hr2 : r2 < p := by omega
      have hmod := congrArg (· % p) heq
      rw [Nat.mul_add_mod_self_right, Nat.mul_add_mod_self_right,
        Nat.mod_eq_of_lt hr1, Nat.mod_eq_of_lt hr2] at hmod
      subst hmod
      have hj : j1 = j2 := Nat.eq_of_mul_eq_mul_right hp.pos (by omega)
      subst hj; rfl
  rw [hsplit]
  -- Step 2: Apply centralBinom_cube_mod_p3 to each (j, r) and factor the double sum!
  have hexpand :
      (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
        ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) ^ 3) =
      (∑ j ∈ Finset.range (m + 1), ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
      (∑ r ∈ Finset.range (m + 1), ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3) +
      6 * (p : ZMod (p ^ 3)) *
        (∑ j ∈ Finset.range (m + 1), (j : ZMod (p ^ 3)) * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
        (∑ r ∈ Finset.range (m + 1), ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
          (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r)) +
      (p : ZMod (p ^ 3)) ^ 2 *
        (∑ j ∈ Finset.range (m + 1), (j : ZMod (p ^ 3)) ^ 2 * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
        (∑ r ∈ Finset.range (m + 1), ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
          (18 * (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r) ^ 2 +
            3 * (harm2 (p ^ 3) r - 2 * harm2 (p ^ 3) (2 * r)))) := by
    have hinner : ∀ j ∈ Finset.range (m + 1), ∀ r ∈ Finset.range (m + 1),
        ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) ^ 3 =
        ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3 *
          ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 +
        6 * (p : ZMod (p ^ 3)) *
          ((j : ZMod (p ^ 3)) * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
          (((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
            (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r)) +
        (p : ZMod (p ^ 3)) ^ 2 *
          ((j : ZMod (p ^ 3)) ^ 2 * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
          (((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
            (18 * (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r) ^ 2 +
              3 * (harm2 (p ^ 3) r - 2 * harm2 (p ^ 3) (2 * r)))) := by
      intro j hj r hr
      rw [Finset.mem_range] at hj hr
      rw [centralBinom_cube_mod_p3 hp hp5 (by omega) (by omega)]
      ring
    calc (∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
            ((Nat.choose (2 * (j * p + r)) (j * p + r) : ℕ) : ZMod (p ^ 3)) ^ 3)
        = ∑ j ∈ Finset.range (m + 1), ∑ r ∈ Finset.range (m + 1),
            (((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3 *
              ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 +
            6 * (p : ZMod (p ^ 3)) *
              ((j : ZMod (p ^ 3)) * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
              (((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
                (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r)) +
            (p : ZMod (p ^ 3)) ^ 2 *
              ((j : ZMod (p ^ 3)) ^ 2 * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
              (((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
                (18 * (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r) ^ 2 +
                  3 * (harm2 (p ^ 3) r - 2 * harm2 (p ^ 3) (2 * r))))) := by
            refine Finset.sum_congr rfl fun j hj => Finset.sum_congr rfl fun r hr => hinner j hj r hr
      _ = _ := by
            simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  rw [hexpand]
  -- Step 3: Evaluate the three terms!
  -- Term 1: S0^2 = 0 in ZMod (p^3) because p^2 ∣ halfS0 p -> p^4 ∣ (halfS0 p)^2 -> p^3 ∣ (halfS0 p)^2!
  have hterm1 : (∑ j ∈ Finset.range (m + 1), ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) *
      (∑ r ∈ Finset.range (m + 1), ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3) = 0 := by
    have heq : (∑ j ∈ Finset.range (m + 1), ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3) =
        (halfS0 p : ZMod (p ^ 3)) := by
      unfold halfS0; push_cast; rfl
    rw [heq, ← sq, ← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    obtain ⟨q, hq⟩ := hS0
    rw [hq, mul_pow, show (p ^ 2) ^ 2 = p ^ 3 * p by ring]
    exact ⟨p * q ^ 2, by ring⟩
  -- Term 2: 6 * p * S1_p3 * T1_p3 = 0 in ZMod (p^3) because both S1 and T1 are 0 in ZMod p (so both divisible by p -> p * p * p = p^3)!
  set S1_p3 : ZMod (p ^ 3) :=
    ∑ j ∈ Finset.range (m + 1), (j : ZMod (p ^ 3)) * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3
  set T1_p3 : ZMod (p ^ 3) :=
    ∑ r ∈ Finset.range (m + 1), ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
      (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r)
  have hcast_S1 : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) S1_p3 = halfS1 p := by
    simp only [S1_p3, halfS1, m, map_sum, map_mul, map_pow, map_natCast]
  have hcast_T1 : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) T1_p3 = halfT1 p := by
    simp only [T1_p3, halfT1, m, map_sum, map_mul, map_pow, map_sub, map_natCast]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    congr 1
    have h_harm : ∀ u : ℕ, u < p →
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (harm1 (p ^ 3) u) = harm1 p u := by
      intro u hu
      unfold harm1
      rw [map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      exact castHom_inv_nat_p hp ht.1 (by omega)
    rw [h_harm (2 * r) (by omega), h_harm r (by omega)]
  have hterm2 : 6 * (p : ZMod (p ^ 3)) * S1_p3 * T1_p3 = 0 := by
    have hS1_dvd : p ∣ S1_p3.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : (S1_p3.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) S1_p3 := by
        conv_rhs => rw [← ZMod.natCast_zmod_val S1_p3]
        rw [map_natCast]
      rw [this, hcast_S1, hS1]
    have hT1_dvd : p ∣ T1_p3.val := by
      rw [← ZMod.natCast_eq_zero_iff]
      have : (T1_p3.val : ZMod p) = ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) T1_p3 := by
        conv_rhs => rw [← ZMod.natCast_zmod_val T1_p3]
        rw [map_natCast]
      rw [this, hcast_T1, hT1]
    obtain ⟨q1, hq1⟩ := hS1_dvd
    obtain ⟨q2, hq2⟩ := hT1_dvd
    rw [← ZMod.natCast_zmod_val S1_p3, ← ZMod.natCast_zmod_val T1_p3, hq1, hq2]
    push_cast
    have hp3 : (p : ZMod (p ^ 3)) ^ 3 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
    linear_combination (6 * (q1 : ZMod (p ^ 3)) * (q2 : ZMod (p ^ 3))) * hp3
  -- Term 3: p^2 * S2_p3 * Cr_p3 = p^2 in ZMod (p^3) because S2 * Cr = 1 in ZMod p!
  set S2_p3 : ZMod (p ^ 3) :=
    ∑ j ∈ Finset.range (m + 1), (j : ZMod (p ^ 3)) ^ 2 * ((Nat.choose (2 * j) j : ℕ) : ZMod (p ^ 3)) ^ 3
  set Cr_p3 : ZMod (p ^ 3) :=
    ∑ r ∈ Finset.range (m + 1), ((Nat.choose (2 * r) r : ℕ) : ZMod (p ^ 3)) ^ 3 *
      (18 * (harm1 (p ^ 3) (2 * r) - harm1 (p ^ 3) r) ^ 2 +
        3 * (harm2 (p ^ 3) r - 2 * harm2 (p ^ 3) (2 * r)))
  have hcast_S2 : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) S2_p3 = halfS2 p := by
    simp only [S2_p3, halfS2, m, map_sum, map_mul, map_pow, map_natCast]
  have hcast_Cr : ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) Cr_p3 = halfCr p := by
    simp only [Cr_p3, halfCr, m, map_sum, map_mul, map_pow, map_add, map_sub, map_natCast, map_ofNat]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [Finset.mem_range] at hr
    have h_h1 : ∀ u : ℕ, u < p →
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (harm1 (p ^ 3) u) = harm1 p u := by
      intro u hu; unfold harm1; rw [map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      exact castHom_inv_nat_p hp ht.1 (by omega)
    have h_h2 : ∀ u : ℕ, u < p →
        ZMod.castHom (dvd_pow_self p (by decide : 3 ≠ 0)) (ZMod p) (harm2 (p ^ 3) u) = harm2 p u := by
      intro u hu; unfold harm2; rw [map_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      rw [Finset.mem_Icc] at ht
      rw [map_pow]
      exact congrArg (· ^ 2) (castHom_inv_nat_p hp ht.1 (by omega))
    rw [h_h1 (2 * r) (by omega), h_h1 r (by omega), h_h2 r (by omega), h_h2 (2 * r) (by omega)]
  have hterm3 : (p : ZMod (p ^ 3)) ^ 2 * S2_p3 * Cr_p3 = (p : ZMod (p ^ 3)) ^ 2 := by
    rw [mul_assoc]
    have := p2_mul_eq_of_cast_p hp (S2_p3 * Cr_p3) 1 (by rw [map_mul, map_one, hcast_S2, hcast_Cr, hS2Cr])
    simpa using this
  rw [hterm1, hterm2, hterm3, zero_add, zero_add]

/-- Reduction of `balaA (p ^ 2)` to `balaA (p * (p - 1)) + 8` modulo `p ^ 3` for prime `p ≥ 5`. -/
theorem balaA_p_sq_mod_p3_of_pred {p : ℕ} (hp : p.Prime) (hp5 : 5 ≤ p)
    (hpred : balaA (p * (p - 1)) ≡ p ^ 2 [MOD p ^ 3]) :
    balaA (p ^ 2) ≡ 8 + p ^ 2 [MOD p ^ 3] := by
  have hp2 : p ≠ 2 := by omega
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rw [← ZMod.natCast_eq_natCast_iff] at hpred ⊢
  unfold balaA at hpred ⊢
  -- Split range (p^2 + 1) = range (p*(p-1) + 1) + Ico (p*(p-1) + 1) (p^2) + {p^2}!
  have hle : p * (p - 1) + 1 ≤ p ^ 2 := by
    have h1 : p * (p - 1) + p = p ^ 2 := by
      rw [Nat.mul_sub_left_distrib, mul_one, ← sq]; exact Nat.sub_add_cancel (by nlinarith)
    omega
  rw [Finset.sum_range_succ]
  have hmid : ∑ k ∈ Finset.range (p ^ 2), (Nat.choose (2 * k) k) ^ 3 =
      (∑ k ∈ Finset.range (p * (p - 1) + 1), (Nat.choose (2 * k) k) ^ 3) +
      (∑ k ∈ Finset.Ico (p * (p - 1) + 1) (p ^ 2), (Nat.choose (2 * k) k) ^ 3) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle]
  rw [hmid]
  push_cast at hpred ⊢
  have hmid_zero : (∑ k ∈ Finset.Ico (p * (p - 1) + 1) (p ^ 2),
      ((Nat.choose (2 * k) k : ℕ) : ZMod (p ^ 3)) ^ 3) = 0 := by
    refine Finset.sum_eq_zero fun k hk => ?_
    rw [Finset.mem_Ico] at hk
    have hdiv : (p - 1) / 2 < k / p := by
      have : p - 1 ≤ k / p := (Nat.le_div_iff_mul_le hp.pos).mpr (by nlinarith)
      omega
    have hdvd := p_dvd_centralBinom_of_div_gt hp hp2 hk.2 hdiv
    rw [← Nat.cast_pow, ZMod.natCast_eq_zero_iff]
    exact p3_dvd_cube_of_p_dvd hdvd
  rw [hmid_zero, add_zero, hpred, centralBinom_sq_prime_mod_p3 hp hp5]
  ring

end Bala79727
