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

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Factorial.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Ring
public import FormalConjecturesForMathlib.NumberTheory.Oeis79727Conj4.HalfSumModP2
public import FormalConjecturesForMathlib.NumberTheory.Oeis79727Conj4.HarmonicHalfSum

/-!
# Proof of Peter Bala's Fourth Conjecture for OEIS A079727

For every finite set $S$ of distinct primes $p \equiv 3, 5, 6 \pmod 7$ (OEIS A003625) and
$n = \prod_{p \in S} p$, we prove
$$n^2 \;\Big|\; \sum_{k=0}^{(n-1)/2} \binom{2k}{k}^3.$$

For each $p \in S$, writing $n = p q$ with $q$ odd, we split the sum into blocks $k = m p + r$
($0 \le r < p$):
1. Terms with $(p - 1) / 2 < r < p$ satisfy $p \mid \binom{2k}{k}$ by Lucas's theorem, hence
   $p^2 \mid \binom{2k}{k}^3$.
2. For all $m \in \mathbb{N}$ (without restricting $m < p$), an exact factorial identity gives
   $\binom{2 m p}{m p} \equiv \binom{2 m}{m} \pmod{p^2}$ and, for $0 \le r \le (p - 1)/2$,
   $$\binom{2(m p + r)}{m p + r}^3 \equiv
     \binom{2 m}{m}^3 \binom{2 r}{r}^3 \bigl(1 + 6 m p (H_{2r} - H_r)\bigr) \pmod{p^2}.$$
3. Summing over $0 \le r \le (p - 1)/2$ vanishes modulo $p^2$: for $p = 3$ directly since
   $S_0(3) = 9$ and $6 \cdot 3 \equiv 0 \pmod 9$; for $p \ge 5$ because $p^2 \mid S_0(p)$
   (`p_sq_dvd_halfS0_of_inert`) and $T_1(p) \equiv 0 \pmod p$ (`halfT1_eq_zero_of_halfS0_zero`).
4. Combining all $p \in S$ via pairwise coprimality of $p^2$ yields $n^2 \mid a((n - 1) / 2)$.
-/

@[expose] public section

open scoped BigOperators

namespace Oeis79727Conj4

/-! ### Part 1: Vanishing for high remainders via Lucas's theorem -/

private lemma p_dvd_centralBinom_of_mod_gt {p k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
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

private lemma p_sq_dvd_cube_of_p_dvd {p a : ℕ} (h : p ∣ a) : p ^ 2 ∣ a ^ 3 := by
  rcases h with ⟨k, rfl⟩
  exact ⟨p * k ^ 3, by ring⟩

/-! ### Part 2: Modular arithmetic helpers in `ZMod (p ^ 2)` -/

private lemma isUnit_natCast_zmod_sq {p t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (ht2 : t < p) :
    IsUnit (t : ZMod (p ^ 2)) := by
  rw [ZMod.isUnit_iff_coprime]
  exact ((hp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt ht1 ht2)).symm).pow_right 2

private lemma isUnit_factorial_zmod_sq {p m : ℕ} (hp : p.Prime) (hm : m < p) :
    IsUnit ((m.factorial : ℕ) : ZMod (p ^ 2)) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Nat.factorial_succ, Nat.cast_mul]
    exact (isUnit_natCast_zmod_sq hp (by omega) hm).mul (ih (by omega))

private lemma p_sq_eq_zero_zmod {p : ℕ} : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  rw [← Nat.cast_pow, ZMod.natCast_self]

private lemma prod_one_add_mul_p_mod_p2 {ι : Type*} [DecidableEq ι] {p : ℕ}
    (s : Finset ι) (f : ι → ZMod (p ^ 2)) :
    ∏ i ∈ s, (1 + (p : ZMod (p ^ 2)) * f i) = 1 + (p : ZMod (p ^ 2)) * ∑ i ∈ s, f i := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha, ih]
    have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := p_sq_eq_zero_zmod
    linear_combination f a * (∑ x ∈ s, f x) * hp2

private lemma p_mul_eq_zero_of_cast_p {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2))
    (h : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) x = 0) :
    (p : ZMod (p ^ 2)) * x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero 2 hp.ne_zero⟩
  have hcast : ((x.val : ℕ) : ZMod p) = 0 := by
    rw [← map_natCast (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)),
      ZMod.natCast_zmod_val, h]
  have hdvd : p ∣ x.val := (ZMod.natCast_eq_zero_iff x.val p).mp hcast
  rcases hdvd with ⟨k, hk⟩
  rw [← ZMod.natCast_zmod_val x, hk, Nat.cast_mul]
  have hp2 : (p : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 0 := by
    rw [← sq]; exact p_sq_eq_zero_zmod
  linear_combination (k : ZMod (p ^ 2)) * hp2

private lemma castHom_inv_nat_p {p t : ℕ} (hp : p.Prime) (ht1 : 1 ≤ t) (ht2 : t < p) :
    ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) ((t : ZMod (p ^ 2))⁻¹) =
      (t : ZMod p)⁻¹ := by
  have hu := isUnit_natCast_zmod_sq hp ht1 ht2
  have hmul : (t : ZMod (p ^ 2)) * (t : ZMod (p ^ 2))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
  have hmap := congrArg (ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)) hmul
  rw [map_mul, map_natCast, map_one] at hmap
  have : Fact p.Prime := ⟨hp⟩
  have ht0 : (t : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff t p).mp h0
    exact Nat.not_dvd_of_pos_of_lt ht1 ht2 hd
  exact mul_left_cancel₀ ht0 (by rw [hmap, mul_inv_cancel₀ ht0])

private lemma harm1_p_sub_one_eq_zero {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    harm1 p (p - 1) = 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h0
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h0
    exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)
  have hpair : harm1 p (p - 1) =
      ∑ j ∈ Finset.Icc 1 (p - 1), ((p - j : ℕ) : ZMod p)⁻¹ := by
    unfold harm1
    refine Finset.sum_bij (fun j _ => p - j) ?_ ?_ ?_ ?_
    · intro j hj
      rw [Finset.mem_Icc] at hj ⊢
      omega
    · intro a ha b hb hab
      rw [Finset.mem_Icc] at ha hb
      omega
    · intro b hb
      rw [Finset.mem_Icc] at hb
      refine ⟨p - b, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
    · intro j hj
      rw [Finset.mem_Icc] at hj
      rw [Nat.sub_sub_self (by omega)]
  have hsum0 : harm1 p (p - 1) + harm1 p (p - 1) = 0 := by
    conv_rhs => rw [← Finset.sum_const_zero (s := Finset.Icc 1 (p - 1))]
    conv_lhs => rhs; rw [hpair]
    unfold harm1
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [Finset.mem_Icc] at hj
    have hneg : ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
      rw [Nat.cast_sub (by omega), ZMod.natCast_self, zero_sub]
    rw [hneg, inv_neg, add_neg_cancel]
  exact mul_left_cancel₀ h2ne (by linear_combination hsum0)

private lemma prod_Icc_eq_factorial (m : ℕ) :
    ∏ j ∈ Finset.Icc 1 m, j = m.factorial := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ih, Nat.factorial_succ, mul_comm]

private lemma prod_shift_Icc_mod_p2 {p : ℕ} (hp : p.Prime) (c r : ℕ) (hr : r < p) :
    ∏ j ∈ Finset.Icc 1 r, ((c * p + j : ℕ) : ZMod (p ^ 2)) =
      ((r.factorial : ℕ) : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) * harm1 (p ^ 2) r)) := by
  have hterm : ∀ j ∈ Finset.Icc 1 r,
      ((c * p + j : ℕ) : ZMod (p ^ 2)) =
        (j : ZMod (p ^ 2)) *
          (1 + (p : ZMod (p ^ 2)) * ((c : ZMod (p ^ 2)) * (j : ZMod (p ^ 2))⁻¹)) := by
    intro j hj
    rw [Finset.mem_Icc] at hj
    have hu := isUnit_natCast_zmod_sq hp hj.1 (by omega)
    have hmul : (j : ZMod (p ^ 2)) * (j : ZMod (p ^ 2))⁻¹ = 1 := ZMod.mul_inv_of_unit _ hu
    push_cast
    linear_combination (c : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) * hmul.symm
  rw [Finset.prod_congr rfl hterm, Finset.prod_mul_distrib, prod_one_add_mul_p_mod_p2,
    ← Finset.mul_sum]
  congr 1
  rw [← Nat.cast_prod, prod_Icc_eq_factorial]

private lemma prod_shift_block_mod_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (c : ℕ) :
    ∏ j ∈ Finset.Icc 1 (p - 1), ((c * p + j : ℕ) : ZMod (p ^ 2)) =
      (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) := by
  rw [prod_shift_Icc_mod_p2 hp c (p - 1) (Nat.sub_lt hp.pos (by decide))]
  have hcast : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
      ((c : ZMod (p ^ 2)) * harm1 (p ^ 2) (p - 1)) = 0 := by
    rw [map_mul, map_natCast]
    have hh : ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
        (harm1 (p ^ 2) (p - 1)) = harm1 p (p - 1) := by
      unfold harm1
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      rw [Finset.mem_Icc] at hj
      exact castHom_inv_nat_p hp hj.1 (by omega)
    rw [hh, harm1_p_sub_one_eq_zero hp hp2, mul_zero]
  rw [p_mul_eq_zero_of_cast_p hp _ hcast, add_zero, mul_one]

/-! ### Part 3: Exact all-$m$ central binomial congruences modulo $p^2$ -/

private lemma factorial_add_eq (a r : ℕ) :
    (a + r).factorial = a.factorial * ∏ j ∈ Finset.Icc 1 r, (a + j) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [Finset.prod_Icc_succ_top (by omega), ← mul_assoc, ← ih,
      show a + (r + 1) = (a + r) + 1 by omega, Nat.factorial_succ, mul_comm]

private lemma factorial_mul_prime_eq (p n : ℕ) (hp : 1 ≤ p) :
    (n * p).factorial =
      n.factorial * p ^ n *
        ∏ a ∈ Finset.range n, ∏ j ∈ Finset.Icc 1 (p - 1), (a * p + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show (n + 1) * p = n * p + p by ring, factorial_add_eq, ih,
      Finset.prod_range_succ, Nat.factorial_succ, pow_succ]
    have hsplit : ∏ j ∈ Finset.Icc 1 p, (n * p + j) =
        (∏ j ∈ Finset.Icc 1 (p - 1), (n * p + j)) * ((n + 1) * p) := by
      have hset : Finset.Icc 1 p = insert p (Finset.Icc 1 (p - 1)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hset, Finset.prod_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
    rw [hsplit]
    ring

private lemma centralBinom_mul_factorial_sq (n : ℕ) :
    (2 * n).choose n * n.factorial ^ 2 = (2 * n).factorial := by
  have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
  rw [show 2 * n - n = n by omega] at h
  linarith [show (2 * n).choose n * n.factorial * n.factorial =
    (2 * n).choose n * n.factorial ^ 2 by ring]

/-- **All-$m$ Babbage congruence for central binomials:**
For every odd prime $p$ and EVERY $m \in \mathbb{N}$ (including $m \ge p$ and $p \mid m$),
$$\binom{2 m p}{m p} \equiv \binom{2 m}{m} \pmod{p^2}.$$ -/
private lemma centralBinom_mul_prime_mod_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (m : ℕ) :
    ((2 * (m * p)).choose (m * p) : ZMod (p ^ 2)) = ((2 * m).choose m : ZMod (p ^ 2)) := by
  set P := ∏ a ∈ Finset.range m, ∏ j ∈ Finset.Icc 1 (p - 1), (a * p + j)
  set Q := ∏ a ∈ Finset.range (2 * m), ∏ j ∈ Finset.Icc 1 (p - 1), (a * p + j)
  have hexact : (2 * (m * p)).choose (m * p) * P ^ 2 = (2 * m).choose m * Q := by
    have h1 := centralBinom_mul_factorial_sq (m * p)
    have h2 := centralBinom_mul_factorial_sq m
    have hf1 := factorial_mul_prime_eq p m hp.one_le
    have hf2 := factorial_mul_prime_eq p (2 * m) hp.one_le
    rw [show 2 * (m * p) = (2 * m) * p by ring] at h1 ⊢
    have hnz : m.factorial ^ 2 * p ^ (2 * m) ≠ 0 :=
      mul_ne_zero (pow_ne_zero 2 (Nat.factorial_ne_zero m)) (pow_ne_zero (2 * m) hp.ne_zero)
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hnz)
    calc (2 * m * p).choose (m * p) * P ^ 2 * (m.factorial ^ 2 * p ^ (2 * m))
        = (2 * m * p).choose (m * p) * (m.factorial * p ^ m * P) ^ 2 := by
          rw [show p ^ (2 * m) = (p ^ m) ^ 2 by rw [← pow_mul, mul_comm]]; ring
      _ = (2 * m * p).choose (m * p) * (m * p).factorial ^ 2 := by rw [← hf1]
      _ = (2 * m * p).factorial := h1
      _ = (2 * m).factorial * p ^ (2 * m) * Q := hf2
      _ = (2 * m).choose m * m.factorial ^ 2 * p ^ (2 * m) * Q := by rw [← h2]
      _ = (2 * m).choose m * Q * (m.factorial ^ 2 * p ^ (2 * m)) := by ring
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hexact
  push_cast at hcast
  have hP : (P : ZMod (p ^ 2)) = (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ m := by
    simp only [P, Nat.cast_prod]
    trans ∏ _a ∈ Finset.range m, (((p - 1).factorial : ℕ) : ZMod (p ^ 2))
    · refine Finset.prod_congr rfl fun a _ => ?_
      exact prod_shift_block_mod_p2 hp hp2 a
    · simp
  have hQ : (Q : ZMod (p ^ 2)) = (((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ (2 * m) := by
    simp only [Q, Nat.cast_prod]
    trans ∏ _a ∈ Finset.range (2 * m), (((p - 1).factorial : ℕ) : ZMod (p ^ 2))
    · refine Finset.prod_congr rfl fun a _ => ?_
      exact prod_shift_block_mod_p2 hp hp2 a
    · simp
  rw [hP, hQ, ← pow_mul, mul_comm m 2] at hcast
  have hu : IsUnit ((((p - 1).factorial : ℕ) : ZMod (p ^ 2)) ^ (2 * m)) :=
    (isUnit_factorial_zmod_sq hp (Nat.sub_lt hp.pos (by decide))).pow (2 * m)
  exact hu.mul_right_cancel hcast

/-- Exact all-$m$ cube expansion modulo $p^2$ for $0 \le r \le (p - 1) / 2$. -/
private lemma centralBinom_shift_cube_mod_p2 {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (m r : ℕ) (hr : r ≤ (p - 1) / 2) :
    ((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 2)) ^ 3 =
      ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 * ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
        (1 + 6 * (m : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) *
          (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)) := by
  have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have h2r_lt : 2 * r < p := by omega
  have hr_lt : r < p := by omega
  set Pr := ∏ j ∈ Finset.Icc 1 r, (m * p + j)
  set P2r := ∏ j ∈ Finset.Icc 1 (2 * r), (2 * m * p + j)
  have hexact : (2 * (m * p + r)).choose (m * p + r) * Pr ^ 2 =
      (2 * (m * p)).choose (m * p) * P2r := by
    have h1 := centralBinom_mul_factorial_sq (m * p + r)
    have h2 := centralBinom_mul_factorial_sq (m * p)
    have hf1 := factorial_add_eq (m * p) r
    have hf2 := factorial_add_eq (2 * (m * p)) (2 * r)
    have hnz : (m * p).factorial ^ 2 ≠ 0 := pow_ne_zero 2 (Nat.factorial_ne_zero _)
    apply Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hnz)
    calc (2 * (m * p + r)).choose (m * p + r) * Pr ^ 2 * (m * p).factorial ^ 2
        = (2 * (m * p + r)).choose (m * p + r) * ((m * p).factorial * Pr) ^ 2 := by ring
      _ = (2 * (m * p + r)).choose (m * p + r) * (m * p + r).factorial ^ 2 := by rw [← hf1]
      _ = (2 * (m * p + r)).factorial := h1
      _ = (2 * (m * p) + 2 * r).factorial := by congr 1; ring
      _ = (2 * (m * p)).factorial * ∏ j ∈ Finset.Icc 1 (2 * r), (2 * (m * p) + j) := hf2
      _ = (2 * (m * p)).factorial * P2r := by
          congr 1; refine Finset.prod_congr rfl fun j _ => by ring
      _ = (2 * (m * p)).choose (m * p) * (m * p).factorial ^ 2 * P2r := by rw [← h2]
      _ = (2 * (m * p)).choose (m * p) * P2r * (m * p).factorial ^ 2 := by ring
  have hcast := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) hexact
  push_cast at hcast
  rw [centralBinom_mul_prime_mod_p2 hp hp2 m] at hcast
  have hPr : (Pr : ZMod (p ^ 2)) =
      ((r.factorial : ℕ) : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2)) * harm1 (p ^ 2) r)) := by
    simpa [Pr, Nat.cast_prod] using prod_shift_Icc_mod_p2 hp m r hr_lt
  have hP2r : (P2r : ZMod (p ^ 2)) =
      (((2 * r).factorial : ℕ) : ZMod (p ^ 2)) *
        (1 + (p : ZMod (p ^ 2)) * (((2 * m : ℕ) : ZMod (p ^ 2)) * harm1 (p ^ 2) (2 * r))) := by
    simpa [P2r, Nat.cast_prod] using prod_shift_Icc_mod_p2 hp (2 * m) (2 * r) h2r_lt
  have hfac2r : (((2 * r).factorial : ℕ) : ZMod (p ^ 2)) =
      ((2 * r).choose r : ZMod (p ^ 2)) * ((r.factorial : ℕ) : ZMod (p ^ 2)) ^ 2 := by
    have := congrArg (Nat.cast : ℕ → ZMod (p ^ 2)) (centralBinom_mul_factorial_sq r)
    push_cast at this; exact this.symm
  rw [hPr, hP2r, hfac2r] at hcast
  have hu : IsUnit (((r.factorial : ℕ) : ZMod (p ^ 2)) ^ 2) :=
    (isUnit_factorial_zmod_sq hp hr_lt).pow 2
  have hlin_cancel :
      ((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 2)) *
          (1 + (p : ZMod (p ^ 2)) * ((m : ZMod (p ^ 2)) * harm1 (p ^ 2) r)) ^ 2 =
        ((2 * m).choose m : ZMod (p ^ 2)) * ((2 * r).choose r : ZMod (p ^ 2)) *
          (1 + (p : ZMod (p ^ 2)) * (((2 * m : ℕ) : ZMod (p ^ 2)) * harm1 (p ^ 2) (2 * r))) := by
    apply hu.mul_right_cancel
    linear_combination hcast
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := p_sq_eq_zero_zmod
  set A : ZMod (p ^ 2) := ((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 2))
  set B : ZMod (p ^ 2) := ((2 * m).choose m : ZMod (p ^ 2)) * ((2 * r).choose r : ZMod (p ^ 2))
  set Hr : ZMod (p ^ 2) := harm1 (p ^ 2) r
  set H2r : ZMod (p ^ 2) := harm1 (p ^ 2) (2 * r)
  set Pz : ZMod (p ^ 2) := (p : ZMod (p ^ 2))
  set Mz : ZMod (p ^ 2) := (m : ZMod (p ^ 2))
  have hA : A = B * (1 + 2 * Mz * Pz * (H2r - Hr)) := by
    have h1 := congrArg (fun z => z * (1 - 2 * Mz * Pz * Hr)) hlin_cancel
    push_cast at h1
    linear_combination h1 +
      (A * (3 * Mz ^ 2 * Hr ^ 2 + 2 * Mz ^ 3 * Pz * Hr ^ 3) -
        B * (4 * Mz ^ 2 * H2r * Hr)) * hp2_zero
  calc A ^ 3 = (B * (1 + 2 * Mz * Pz * (H2r - Hr))) ^ 3 := by rw [hA]
    _ = ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 * ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
          (1 + 6 * Mz * Pz * (H2r - Hr)) := by
        simp only [B]
        linear_combination
          ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 * ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
            (12 * Mz ^ 2 * (H2r - Hr) ^ 2 + 8 * Mz ^ 3 * Pz * (H2r - Hr) ^ 3) * hp2_zero

/-! ### Part 4: Half-block vanishing and odd-multiple divisibility -/

/-- Every half-block sum $\sum_{r=0}^{(p-1)/2} \binom{2(m p + r)}{m p + r}^3$ is divisible by $p^2$
for every $m \in \mathbb{N}$ and every prime $p \equiv 3, 5, 6 \pmod 7$. -/
private lemma halfBlock_dvd_p2 {p : ℕ} (hp : p.Prime)
    (hmod : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) (m : ℕ) :
    p ^ 2 ∣ ∑ r ∈ Finset.range ((p - 1) / 2 + 1), (2 * (m * p + r)).choose (m * p + r) ^ 3 := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hsum :
      ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
          ((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 2)) ^ 3 =
        ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 * (halfS0 p : ZMod (p ^ 2)) +
          6 * (m : ZMod (p ^ 2)) * ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 *
            ((p : ZMod (p ^ 2)) *
              ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
                ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
                  (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)) := by
    have hcongr :
        ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
            ((2 * (m * p + r)).choose (m * p + r) : ZMod (p ^ 2)) ^ 3 =
          ∑ r ∈ Finset.range ((p - 1) / 2 + 1),
            (((2 * m).choose m : ZMod (p ^ 2)) ^ 3 * ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 +
              6 * (m : ZMod (p ^ 2)) * ((2 * m).choose m : ZMod (p ^ 2)) ^ 3 *
                (p : ZMod (p ^ 2)) *
                  (((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
                    (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r))) := by
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [Finset.mem_range] at hr
      rw [centralBinom_shift_cube_mod_p2 hp hp2 m r (by omega)]
      ring
    rw [hcongr, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    unfold halfS0
    push_cast
    ring
  rw [hsum]
  by_cases hp3 : p = 3
  · subst hp3
    have hS0 : (halfS0 3 : ZMod (3 ^ 2)) = 0 := by decide
    have h63 : (6 : ZMod (3 ^ 2)) * (3 : ZMod (3 ^ 2)) = 0 := by decide
    rw [hS0, mul_zero, zero_add]
    linear_combination (m : ZMod (3 ^ 2)) * ((2 * m).choose m : ZMod (3 ^ 2)) ^ 3 *
      (∑ r ∈ Finset.range ((3 - 1) / 2 + 1),
        ((2 * r).choose r : ZMod (3 ^ 2)) ^ 3 * (harm1 (3 ^ 2) (2 * r) - harm1 (3 ^ 2) r)) * h63
  · have hp5 : 5 ≤ p := by
      have := hp.two_le
      have h4 : p ≠ 4 := by intro h; subst h; exact (by decide : ¬ Nat.Prime 4) hp
      omega
    have hp7 : p ≠ 7 := by intro h; subst h; omega
    have hodd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have : Fact p.Prime := ⟨hp⟩
    have hS0_dvd : p ^ 2 ∣ halfS0 p := p_sq_dvd_halfS0_of_inert hp hp5 hmod
    have hS0_p2 : (halfS0 p : ZMod (p ^ 2)) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hS0_dvd
    have hS0_p : (halfS0 p : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).mpr (dvd_trans (dvd_pow_self p (by decide : 2 ≠ 0)) hS0_dvd)
    have hT1_zero : halfT1 p = 0 := halfT1_eq_zero_of_halfS0_zero hp5 hp7 hS0_p
    have hcast_T1 :
        ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)
          (∑ r ∈ Finset.range ((p - 1) / 2 + 1),
            ((2 * r).choose r : ZMod (p ^ 2)) ^ 3 *
              (harm1 (p ^ 2) (2 * r) - harm1 (p ^ 2) r)) = 0 := by
      rw [map_sum]
      trans halfT1 p
      · unfold halfT1
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [Finset.mem_range] at hr
        rw [map_mul, map_pow, map_natCast, map_sub]
        congr 1
        have hch : ∀ u, u < p →
            ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p) (harm1 (p ^ 2) u) =
              harm1 p u := by
          intro u hu
          unfold harm1
          rw [map_sum]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [Finset.mem_Icc] at hj
          exact castHom_inv_nat_p hp hj.1 (by omega)
        rw [hch (2 * r) (by omega), hch r (by omega)]
      · exact hT1_zero
    rw [hS0_p2, p_mul_eq_zero_of_cast_p hp _ hcast_T1, mul_zero, mul_zero, add_zero]

/-- A full block $\sum_{r=0}^{p-1} \binom{2(m p + r)}{m p + r}^3$ is divisible by $p^2$. -/
private lemma fullBlock_dvd_p2 {p : ℕ} (hp : p.Prime)
    (hmod : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) (m : ℕ) :
    p ^ 2 ∣ ∑ r ∈ Finset.range p, (2 * (m * p + r)).choose (m * p + r) ^ 3 := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hle : (p - 1) / 2 + 1 ≤ p := by omega
  have hsplit : ∑ r ∈ Finset.range p, (2 * (m * p + r)).choose (m * p + r) ^ 3 =
      (∑ r ∈ Finset.range ((p - 1) / 2 + 1), (2 * (m * p + r)).choose (m * p + r) ^ 3) +
      (∑ r ∈ Finset.Ico ((p - 1) / 2 + 1) p, (2 * (m * p + r)).choose (m * p + r) ^ 3) := by
    rw [← Finset.sum_range_add_sum_Ico _ hle]
  rw [hsplit]
  refine dvd_add (halfBlock_dvd_p2 hp hmod m) ?_
  refine Finset.dvd_sum fun r hr => ?_
  rw [Finset.mem_Ico] at hr
  refine p_sq_dvd_cube_of_p_dvd (p_dvd_centralBinom_of_mod_gt hp hp2 ?_)
  rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr.2]
  omega

/-- For any prime $p \equiv 3, 5, 6 \pmod 7$ and any odd integer $q$,
$p^2 \mid \sum_{k=0}^{(p q - 1)/2} \binom{2k}{k}^3$. -/
private lemma prime_sq_dvd_sum_odd_mul {p q : ℕ} (hp : p.Prime)
    (hmod : p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6) (hq : Odd q) :
    p ^ 2 ∣ ∑ k ∈ Finset.range ((p * q - 1) / 2 + 1), (2 * k).choose k ^ 3 := by
  rcases hq with ⟨Q, rfl⟩
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hodd_p : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  have hlim : (p * (2 * Q + 1) - 1) / 2 + 1 = Q * p + ((p - 1) / 2 + 1) := by
    have h1 : p * (2 * Q + 1) - 1 = 2 * (Q * p) + (p - 1) := by
      have hp1 : 1 ≤ p := hp.one_le
      have hmul : p * (2 * Q + 1) = 2 * (Q * p) + p := by ring
      omega
    rw [h1]
    omega
  rw [hlim, Finset.sum_range_add]
  refine dvd_add ?_ (halfBlock_dvd_p2 hp hmod Q)
  clear hlim
  induction Q with
  | zero => simp
  | succ Q ih =>
    rw [show (Q + 1) * p = Q * p + p by ring, Finset.sum_range_add]
    exact dvd_add ih (fullBlock_dvd_p2 hp hmod Q)

/-! ### Part 5: Main Theorem (Peter Bala's Fourth Conjecture for OEIS A079727) -/

/-- **Peter Bala's Fourth Conjecture (OEIS A079727):**
If $S$ is a finite set of distinct primes congruent to $3, 5$, or $6 \pmod 7$, and
$n = \prod_{p \in S} p$, then $n^2 \mid \sum_{k=0}^{(n-1)/2} \binom{2k}{k}^3$. -/
theorem conjecture4_proof (S : Finset ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ (p % 7 = 3 ∨ p % 7 = 5 ∨ p % 7 = 6)) :
    (∏ p ∈ S, p) ^ 2 ∣ ∑ k ∈ Finset.range ((∏ p ∈ S, p - 1) / 2 + 1), (2 * k).choose k ^ 3 := by
  set M := ∑ k ∈ Finset.range ((∏ p ∈ S, p - 1) / 2 + 1), (2 * k).choose k ^ 3
  have hdvd : ∀ p ∈ S, p ^ 2 ∣ M := by
    intro p hp
    have hprod : ∏ r ∈ S, r = p * ∏ r ∈ S.erase p, r := (Finset.mul_prod_erase S id hp).symm
    have hodd_q : Odd (∏ r ∈ S.erase p, r) := by
      refine Finset.prod_induction (fun r => r) Odd (fun _ _ ha hb => ha.mul hb) odd_one ?_
      intro r hr
      have hrS := hS r (Finset.mem_of_mem_erase hr)
      have hr2 : r ≠ 2 := by intro h; subst h; omega
      exact hrS.1.odd_of_ne_two hr2
    simpa only [M, hprod] using prime_sq_dvd_sum_odd_mul (hS p hp).1 (hS p hp).2 hodd_q
  have hprod_dvd : ∀ T : Finset ℕ, T ⊆ S → (∏ p ∈ T, p ^ 2) ∣ M := by
    intro T hTS
    induction T using Finset.induction_on with
    | empty => simp
    | insert a T ha ih =>
      rw [Finset.prod_insert ha]
      have haS : a ∈ S := hTS (Finset.mem_insert_self a T)
      have hTS' : T ⊆ S := fun x hx => hTS (Finset.mem_insert_of_mem hx)
      have hcop : Nat.Coprime (a ^ 2) (∏ p ∈ T, p ^ 2) := by
        refine Nat.Coprime.prod_right fun p hp => ?_
        have hne : a ≠ p := fun h => ha (h ▸ hp)
        exact ((Nat.coprime_primes (hS a haS).1 (hS p (hTS' hp)).1).mpr hne).pow 2 2
      exact hcop.mul_dvd_of_dvd_of_dvd (hdvd a haS) (ih hTS')
  rw [← Finset.prod_pow]
  exact hprod_dvd S (Finset.Subset.refl S)

end Oeis79727Conj4
