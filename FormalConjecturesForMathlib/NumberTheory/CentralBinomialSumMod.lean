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
public import Mathlib.Data.Nat.Choose.Lucas
public import Mathlib.Data.Nat.Choose.Sum
public import Mathlib.Data.Rat.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Supercongruences for $\sum_{k=0}^{p-1} \sum_{j=0}^k \binom{k}{j}\binom{k-j}{j}\binom{k+j}{j}$

This file proves the modulo-$p^2$ congruences for the partial sums of OEIS A208425,
$$a(n) = \sum_{k=0}^n \binom{n}{k} \binom{n-k}{k} \binom{n+k}{k},$$
for all primes $p \equiv 1 \pmod 3$ and $p \equiv 2 \pmod 3$.

The proof is completely elementary and self-contained over `ZMod p` and `Polynomial (ZMod p)`:
1. Rewriting each summand as $\binom{3k}{k}\binom{2k}{k}\binom{n+k}{3k}$ and applying the
   hockey-stick identity reduces $\sum_{n=0}^{p-1} a(n)$ to
   $\sum_{k=0}^{(p-1)/2} \binom{3k}{k}\binom{2k}{k}\binom{p+k}{3k+1}$.
2. For $p \equiv 1 \pmod 3$, the term $k_0 = (p-1)/3$ already matches $\binom{2k_0}{k_0} \pmod{p^2}$
   by pairing $(p - j)(p + j) \equiv -j^2 \pmod{p^2}$, while the remaining terms reduce modulo $p^2$
   to $p \sum_{k \neq k_0} \frac{\binom{2k}{k}}{3k+1}$.
3. For $p \equiv 2 \pmod 3$ ($p > 2$), every term is divisible by $p$, reducing modulo $p^2$ to
   $p \sum_{k=0}^{(p-1)/2} \frac{\binom{2k}{k}}{3k+1}$.
4. Both modulo-$p$ sums are evaluated via the exact polynomial 3-isogeny identities
   $4(1 - X^3)^3 - 27 X^6 = (1 - 4 X^3)(X^3 + 2)^2$ and
   $(W^3 - 4)^3 + 27 W^6 = (W^3 - 1)(W^3 + 8)^2$ in `Polynomial (ZMod p)`,
   together with Lucas's theorem and Wilson's theorem.
-/

@[expose] public section

namespace CentralBinomialSumMod

open Finset Nat Polynomial

/-! ### Part 1: Combinatorial and hockey-stick identities over `ℕ` -/

/-- The summand of OEIS A208425. -/
def trinomialTerm (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.range (n + 1), n.choose k * (n - k).choose k * (n + k).choose k

/-- Each term after swapping summation and applying the hockey-stick identity. -/
def hockeyTerm (p k : ℕ) : ℕ :=
  (3 * k).choose k * (2 * k).choose k * (p + k).choose (3 * k + 1)

theorem sum_range_choose (N c : ℕ) :
    ∑ r ∈ Finset.range N, r.choose c = N.choose (c + 1) := by
  induction N with
  | zero => simp
  | succ N ih =>
    rw [Finset.sum_range_succ, ih, Nat.choose_succ_succ, add_comm]

theorem choose_triple_eq (n k : ℕ) :
    n.choose k * (n - k).choose k * (n + k).choose k =
      (3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k) := by
  by_cases h : 2 * k ≤ n
  · have hkn : k ≤ n := by omega
    have hknk : k ≤ n - k := by omega
    have h3kn : 3 * k ≤ n + k := by omega
    have hpos : 0 < (k !) ^ 3 * (n - 2 * k)! * (3 * k)! * (2 * k)! * n ! * (n - k)! := by
      positivity
    apply Nat.eq_of_mul_eq_mul_right hpos
    have h1 : n.choose k * k ! * (n - k)! = n ! :=
      Nat.choose_mul_factorial_mul_factorial hkn
    have h2 : (n - k).choose k * k ! * (n - 2 * k)! = (n - k)! := by
      have := Nat.choose_mul_factorial_mul_factorial hknk
      rwa [show n - k - k = n - 2 * k by omega] at this
    have h3 : (n + k).choose k * k ! * n ! = (n + k)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + k by omega)
      rwa [show n + k - k = n by omega] at this
    have h4 : (3 * k).choose k * k ! * (2 * k)! = (3 * k)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
      rwa [show 3 * k - k = 2 * k by omega] at this
    have h5 : (2 * k).choose k * k ! * k ! = (2 * k)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rwa [show 2 * k - k = k by omega] at this
    have h6 : (n + k).choose (3 * k) * (3 * k)! * (n - 2 * k)! = (n + k)! := by
      have := Nat.choose_mul_factorial_mul_factorial h3kn
      rwa [show n + k - 3 * k = n - 2 * k by omega] at this
    calc
      n.choose k * (n - k).choose k * (n + k).choose k *
          ((k !) ^ 3 * (n - 2 * k)! * (3 * k)! * (2 * k)! * n ! * (n - k)!)
        = (n.choose k * k ! * (n - k)!) * ((n - k).choose k * k ! * (n - 2 * k)!) *
            ((n + k).choose k * k ! * n !) * (3 * k)! * (2 * k)! := by ring
      _ = n ! * (n - k)! * (n + k)! * (3 * k)! * (2 * k)! := by rw [h1, h2, h3]
      _ = ((3 * k).choose k * k ! * (2 * k)!) * ((2 * k).choose k * k ! * k !) *
            ((n + k).choose (3 * k) * (3 * k)! * (n - 2 * k)!) * n ! * (n - k)! := by
            rw [h4, h5, h6]; ring
      _ = (3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k) *
            ((k !) ^ 3 * (n - 2 * k)! * (3 * k)! * (2 * k)! * n ! * (n - k)!) := by ring
  · have h1 : (n - k).choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    have h2 : (n + k).choose (3 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h1, h2]

theorem sum_trinomialTerm_eq_hockeyStick (p : ℕ) (hp_odd : p % 2 = 1) :
    ∑ n ∈ Finset.range p, trinomialTerm n =
      ∑ k ∈ Finset.range ((p - 1) / 2 + 1), hockeyTerm p k := by
  have h1 : ∀ n ∈ Finset.range p,
      trinomialTerm n =
        ∑ k ∈ Finset.range p,
          (3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k) := by
    intro n hn
    simp only [Finset.mem_range] at hn
    unfold trinomialTerm
    simp_rw [choose_triple_eq]
    apply Finset.sum_subset
    · intro k hk
      simp only [Finset.mem_range] at hk ⊢
      omega
    · intro k _ hkn
      simp only [Finset.mem_range] at hkn
      have h0 : (n + k).choose (3 * k) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      simp [h0]
  rw [Finset.sum_congr rfl h1, Finset.sum_comm]
  have h2 : ∀ k ∈ Finset.range p,
      ∑ n ∈ Finset.range p, (3 * k).choose k * (2 * k).choose k * (n + k).choose (3 * k) =
        hockeyTerm p k := by
    intro k _
    rw [← Finset.mul_sum]
    unfold hockeyTerm
    congr 1
    have hshift : ∑ n ∈ Finset.range p, (n + k).choose (3 * k) =
        ∑ r ∈ Finset.range (p + k), r.choose (3 * k) := by
      have hsplit := Finset.sum_range_add (fun r => r.choose (3 * k)) k p
      have hzero : ∑ r ∈ Finset.range k, r.choose (3 * k) = 0 := by
        apply Finset.sum_eq_zero
        intro r hr
        simp only [Finset.mem_range] at hr
        exact Nat.choose_eq_zero_of_lt (by omega)
      rw [add_comm k p] at hsplit
      have : ∑ x ∈ Finset.range p, (k + x).choose (3 * k) =
          ∑ n ∈ Finset.range p, (n + k).choose (3 * k) := by
        refine Finset.sum_congr rfl fun n _ => ?_
        rw [add_comm]
      rw [← this]
      have hsplit2 := Finset.sum_range_add (fun r => r.choose (3 * k)) k p
      rw [hzero, zero_add] at hsplit2
      rw [add_comm p k]
      exact hsplit2.symm
    rw [hshift, sum_range_choose]
  rw [Finset.sum_congr rfl h2]
  symm
  apply Finset.sum_subset
  · intro k hk
    simp only [Finset.mem_range] at hk ⊢
    omega
  · intro k hk hknot
    simp only [Finset.mem_range] at hk hknot
    unfold hockeyTerm
    have h0 : (p + k).choose (3 * k + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]

theorem prod_Icc_cast_eq_factorial {R : Type*} [CommSemiring R] (n : ℕ) :
    (∏ j ∈ Finset.Icc 1 n, (j : R)) = (n ! : R) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]; push_cast; ring

theorem prod_Icc_add_eq_factorial_div (p k : ℕ) (hp : 0 < p) :
    (p - 1)! * p * (∏ j ∈ Finset.Icc 1 k, (p + j)) = (p + k)! := by
  induction k with
  | zero =>
    simp only [Finset.Icc_eq_empty_of_lt (by decide : 0 < 1), Finset.prod_empty, mul_one, add_zero]
    cases p with
    | zero => omega
    | succ q => simp [Nat.factorial_succ, mul_comm]
  | succ k ih =>
    rw [show Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp)]
    rw [show (p - 1)! * p * ((p + (k + 1)) * ∏ j ∈ Finset.Icc 1 k, (p + j)) =
        (p + (k + 1)) * ((p - 1)! * p * ∏ j ∈ Finset.Icc 1 k, (p + j)) by ring]
    rw [ih, show p + (k + 1) = (p + k) + 1 by omega, Nat.factorial_succ]

theorem prod_Icc_sub_mul_factorial (p m : ℕ) (hm : m < p) :
    (∏ j ∈ Finset.Icc 1 m, (p - j)) * (p - 1 - m)! = (p - 1)! := by
  induction m with
  | zero => simp
  | succ m ih =>
    have hm' : m < p := by omega
    rw [show Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
    rw [Finset.prod_insert (by simp)]
    have hfac : (p - (m + 1)) * (p - 1 - (m + 1))! = (p - 1 - m)! := by
      have : p - (m + 1) = (p - 1 - (m + 1)) + 1 := by omega
      rw [this, ← Nat.factorial_succ, show p - 1 - (m + 1) + 1 = p - 1 - m by omega]
    calc
      (p - (m + 1)) * (∏ j ∈ Finset.Icc 1 m, (p - j)) * (p - 1 - (m + 1))!
        = (∏ j ∈ Finset.Icc 1 m, (p - j)) * ((p - (m + 1)) * (p - 1 - (m + 1))!) := by ring
      _ = (∏ j ∈ Finset.Icc 1 m, (p - j)) * (p - 1 - m)! := by rw [hfac]
      _ = (p - 1)! := ih hm'

theorem hockeyTerm_mul_eq (p k : ℕ) (hk : 2 * k < p) :
    hockeyTerm p k * (3 * k + 1) * (k !) ^ 3 =
      p * (∏ j ∈ Finset.Icc 1 k, (p + j)) * (∏ j ∈ Finset.Icc 1 (2 * k), (p - j)) := by
  have hpos : 0 < (p - 1 - 2 * k)! * (3 * k)! * (2 * k)! := by positivity
  apply Nat.eq_of_mul_eq_mul_right hpos
  unfold hockeyTerm
  have h1 : (3 * k).choose k * k ! * (2 * k)! = (3 * k)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 3 * k by omega)
    rwa [show 3 * k - k = 2 * k by omega] at this
  have h2 : (2 * k).choose k * k ! * k ! = (2 * k)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
    rwa [show 2 * k - k = k by omega] at this
  have h3 : (p + k).choose (3 * k + 1) * (3 * k + 1)! * (p - 1 - 2 * k)! = (p + k)! := by
    have := Nat.choose_mul_factorial_mul_factorial (show 3 * k + 1 ≤ p + k by omega)
    rwa [show p + k - (3 * k + 1) = p - 1 - 2 * k by omega] at this
  have h4 : (3 * k + 1)! = (3 * k + 1) * (3 * k)! := Nat.factorial_succ (3 * k)
  have h5 : (∏ j ∈ Finset.Icc 1 (2 * k), (p - j)) * (p - 1 - 2 * k)! = (p - 1)! :=
    prod_Icc_sub_mul_factorial p (2 * k) hk
  have h6 : (p - 1)! * p * (∏ j ∈ Finset.Icc 1 k, (p + j)) = (p + k)! :=
    prod_Icc_add_eq_factorial_div p k (by omega)
  calc
    (3 * k).choose k * (2 * k).choose k * (p + k).choose (3 * k + 1) * (3 * k + 1) * (k !) ^ 3 *
        ((p - 1 - 2 * k)! * (3 * k)! * (2 * k)!)
      = ((3 * k).choose k * k ! * (2 * k)!) * ((2 * k).choose k * k ! * k !) *
          ((p + k).choose (3 * k + 1) * ((3 * k + 1) * (3 * k)!) * (p - 1 - 2 * k)!) := by ring
    _ = (3 * k)! * (2 * k)! * (p + k)! := by rw [h1, h2, ← h4, h3]
    _ = ((p - 1)! * p * ∏ j ∈ Finset.Icc 1 k, (p + j)) * (3 * k)! * (2 * k)! := by rw [h6]; ring
    _ = (((∏ j ∈ Finset.Icc 1 (2 * k), (p - j)) * (p - 1 - 2 * k)!) * p *
          ∏ j ∈ Finset.Icc 1 k, (p + j)) * (3 * k)! * (2 * k)! := by rw [h5]
    _ = p * (∏ j ∈ Finset.Icc 1 k, (p + j)) * (∏ j ∈ Finset.Icc 1 (2 * k), (p - j)) *
          ((p - 1 - 2 * k)! * (3 * k)! * (2 * k)!) := by ring

/-! ### Part 2: Modular reductions in `ZMod p` and `ZMod (p ^ 2)` -/

theorem prime_dvd_factorial_le {p k : ℕ} (hp : p.Prime) (h : p ∣ k !) : p ≤ k := by
  induction k with
  | zero =>
    simp only [Nat.factorial_zero] at h
    have := Nat.le_of_dvd (by decide) h
    have := hp.two_le
    omega
  | succ k ih =>
    rw [Nat.factorial_succ] at h
    rcases hp.dvd_mul.mp h with h1 | h2
    · exact Nat.le_of_dvd (by omega) h1
    · exact le_trans (ih h2) (Nat.le_succ k)

theorem factorial_ne_zero_zmod (p : ℕ) [hp : Fact p.Prime] {k : ℕ} (hk : k < p) :
    ((k ! : ℕ) : ZMod p) ≠ 0 := by
  intro h
  have hdvd : p ∣ k ! := (ZMod.natCast_eq_zero_iff (k !) p).mp h
  have hle : p ≤ k := prime_dvd_factorial_le hp.out hdvd
  omega

theorem hockeyTerm_div_p_zmod (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (k : ℕ) (hk : k ≤ (p - 1) / 2) (h3k : ¬ p ∣ (3 * k + 1)) :
    p ∣ hockeyTerm p k ∧
      (((hockeyTerm p k / p : ℕ) : ZMod p) =
        ((2 * k).choose k : ZMod p) / (3 * k + 1 : ZMod p)) := by
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have h2kp : 2 * k < p := by omega
  have hkp : k < p := by omega
  have hkey := hockeyTerm_mul_eq p k h2kp
  have hdvd_prod : p ∣ hockeyTerm p k * ((3 * k + 1) * (k !) ^ 3) := by
    refine ⟨(∏ j ∈ Finset.Icc 1 k, (p + j)) * (∏ j ∈ Finset.Icc 1 (2 * k), (p - j)), ?_⟩
    linarith [hkey]
  have hndvd_fac : ¬ p ∣ (k !) ^ 3 := by
    intro h
    have h1 : p ∣ k ! := hp.out.dvd_of_dvd_pow h
    have h2 : p ≤ k := prime_dvd_factorial_le hp.out h1
    omega
  have hndvd : ¬ p ∣ (3 * k + 1) * (k !) ^ 3 := by
    intro h
    rcases hp.out.dvd_mul.mp h with h1 | h2
    · exact h3k h1
    · exact hndvd_fac h2
  have hdvd : p ∣ hockeyTerm p k := (hp.out.dvd_mul.mp hdvd_prod).resolve_right hndvd
  refine ⟨hdvd, ?_⟩
  have hdiv : hockeyTerm p k / p * (3 * k + 1) * (k !) ^ 3 =
      (∏ j ∈ Finset.Icc 1 k, (p + j)) * (∏ j ∈ Finset.Icc 1 (2 * k), (p - j)) := by
    apply Nat.eq_of_mul_eq_mul_left hp.out.pos
    calc
      p * (hockeyTerm p k / p * (3 * k + 1) * (k !) ^ 3)
        = (p * (hockeyTerm p k / p)) * (3 * k + 1) * (k !) ^ 3 := by ring
      _ = hockeyTerm p k * (3 * k + 1) * (k !) ^ 3 := by rw [Nat.mul_div_cancel' hdvd]
      _ = p * (∏ j ∈ Finset.Icc 1 k, (p + j)) * (∏ j ∈ Finset.Icc 1 (2 * k), (p - j)) := hkey
      _ = p * ((∏ j ∈ Finset.Icc 1 k, (p + j)) * (∏ j ∈ Finset.Icc 1 (2 * k), (p - j))) := by ring
  have hcast := congr_arg (Nat.cast (R := ZMod p)) hdiv
  push_cast at hcast
  have hprod1 : (∏ j ∈ Finset.Icc 1 k, ((p : ZMod p) + (j : ZMod p))) = (k ! : ZMod p) := by
    have : ∀ j ∈ Finset.Icc 1 k, ((p : ZMod p) + (j : ZMod p)) = (j : ZMod p) := by
      intro j _; simp
    rw [Finset.prod_congr rfl this]
    exact prod_Icc_cast_eq_factorial k
  have hprod2 : (∏ j ∈ Finset.Icc 1 (2 * k), ((p - j : ℕ) : ZMod p)) = ((2 * k)! : ZMod p) := by
    have hneg : ∀ j ∈ Finset.Icc 1 (2 * k), ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
    rw [Finset.prod_congr rfl hneg, Finset.prod_neg]
    have hcard : (Finset.Icc 1 (2 * k)).card = 2 * k := by simp
    rw [hcard, show (-1 : ZMod p) ^ (2 * k) = 1 by rw [pow_mul]; simp, one_mul]
    exact prod_Icc_cast_eq_factorial (2 * k)
  rw [hprod1, hprod2] at hcast
  have h3k_ne : ((3 * k + 1 : ℕ) : ZMod p) ≠ 0 := by
    intro h
    exact h3k ((ZMod.natCast_eq_zero_iff (3 * k + 1) p).mp h)
  have h3k_ne' : (3 * (k : ZMod p) + 1) ≠ 0 := by
    simpa [Nat.cast_add, Nat.cast_mul] using h3k_ne
  have hkfac_ne : ((k ! : ℕ) : ZMod p) ≠ 0 := factorial_ne_zero_zmod p hkp
  have hch : ((2 * k).choose k : ZMod p) * (k ! : ZMod p) ^ 2 = ((2 * k)! : ZMod p) := by
    have hnat : (2 * k).choose k * k ! * k ! = (2 * k)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
      rwa [show 2 * k - k = k by omega] at this
    have hc := congr_arg (Nat.cast (R := ZMod p)) hnat
    push_cast at hc
    linear_combination hc
  rw [eq_div_iff h3k_ne']
  have hmul : (((hockeyTerm p k / p : ℕ) : ZMod p) * (3 * (k : ZMod p) + 1) -
      ((2 * k).choose k : ZMod p)) * (k ! : ZMod p) ^ 3 = 0 := by
    calc
      (((hockeyTerm p k / p : ℕ) : ZMod p) * (3 * (k : ZMod p) + 1) -
          ((2 * k).choose k : ZMod p)) * (k ! : ZMod p) ^ 3
        = ((hockeyTerm p k / p : ℕ) : ZMod p) * (3 * (k : ZMod p) + 1) * (k ! : ZMod p) ^ 3 -
            (k ! : ZMod p) * (((2 * k).choose k : ZMod p) * (k ! : ZMod p) ^ 2) := by ring
      _ = (k ! : ZMod p) * ((2 * k)! : ZMod p) - (k ! : ZMod p) * ((2 * k)! : ZMod p) := by
            rw [hcast, hch]
      _ = 0 := sub_self _
  have hne3 : (k ! : ZMod p) ^ 3 ≠ 0 := pow_ne_zero 3 hkfac_ne
  exact sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_right hne3)

theorem hockeyTerm_mod_p_sq_at_k0 (p : ℕ) [hp : Fact p.Prime] (hmod : p % 3 = 1) :
    (hockeyTerm p ((p - 1) / 3) : ZMod (p ^ 2)) =
      ((2 * ((p - 1) / 3)).choose ((p - 1) / 3) : ZMod (p ^ 2)) := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  set k₀ := (p - 1) / 3 with hk₀_def
  have h3k₀ : 3 * k₀ = p - 1 := by omega
  have hk₀_even : k₀ % 2 = 0 := by omega
  have hk₀_lt : k₀ < p := by omega
  have hterm : hockeyTerm p k₀ =
      (p - 1).choose k₀ * (p + k₀).choose k₀ * (2 * k₀).choose k₀ := by
    unfold hockeyTerm
    rw [h3k₀, show p - 1 + 1 = p by omega]
    have hsym : (p + k₀).choose p = (p + k₀).choose k₀ := by
      rw [← Nat.choose_symm (show k₀ ≤ p + k₀ by omega), Nat.add_sub_cancel]
    rw [hsym]
    ring
  rw [hterm]
  suffices h1 : (((p - 1).choose k₀ * (p + k₀).choose k₀ : ℕ) : ZMod (p ^ 2)) = 1 by
    push_cast at h1 ⊢
    rw [h1, one_mul]
  -- Prove ((p - 1).choose k₀ * (p + k₀).choose k₀) * (k₀!)^2 ≡ (k₀!)^2 (mod p^2)
  have hnat1 : (p - 1).choose k₀ * k₀ ! = ∏ j ∈ Finset.Icc 1 k₀, (p - j) := by
    have hpos : 0 < (p - 1 - k₀)! := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [Nat.choose_mul_factorial_mul_factorial (by omega : k₀ ≤ p - 1)]
    exact (prod_Icc_sub_mul_factorial p k₀ hk₀_lt).symm
  have hnat2 : (p + k₀).choose k₀ * k₀ ! = ∏ j ∈ Finset.Icc 1 k₀, (p + j) := by
    have hpos : 0 < p ! := Nat.factorial_pos _
    apply Nat.eq_of_mul_eq_mul_right hpos
    have hc := Nat.choose_mul_factorial_mul_factorial (show k₀ ≤ p + k₀ by omega)
    rw [Nat.add_sub_cancel] at hc
    rw [hc]
    have hfac := prod_Icc_add_eq_factorial_div p k₀ hp.out.pos
    have hp_fac : (p - 1)! * p = p ! := by
      cases p with
      | zero => exact absurd hp.out (by decide)
      | succ q => simp [Nat.factorial_succ, mul_comm]
    rw [hp_fac] at hfac
    linarith [hfac]
  have hprod_nat : ((p - 1).choose k₀ * (p + k₀).choose k₀) * (k₀ ! ^ 2) =
      ∏ j ∈ Finset.Icc 1 k₀, ((p - j) * (p + j)) := by
    rw [Finset.prod_mul_distrib, ← hnat1, ← hnat2]; ring
  have hcast := congr_arg (Nat.cast (R := ZMod (p ^ 2))) hprod_nat
  push_cast at hcast
  have hpair : ∀ j ∈ Finset.Icc 1 k₀,
      ((p - j : ℕ) : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) + (j : ZMod (p ^ 2))) =
        -((j : ZMod (p ^ 2)) ^ 2) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [Nat.cast_sub (by omega : j ≤ p)]
    have hp2z : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
      rw [← Nat.cast_pow, ZMod.natCast_self]
    calc
      ((p : ZMod (p ^ 2)) - (j : ZMod (p ^ 2))) * ((p : ZMod (p ^ 2)) + (j : ZMod (p ^ 2)))
        = (p : ZMod (p ^ 2)) ^ 2 - (j : ZMod (p ^ 2)) ^ 2 := by ring
      _ = -(j : ZMod (p ^ 2)) ^ 2 := by rw [hp2z, zero_sub]
  rw [Finset.prod_congr rfl hpair, Finset.prod_neg] at hcast
  have hcard : (Finset.Icc 1 k₀).card = k₀ := by simp
  have heven_neg : (-1 : ZMod (p ^ 2)) ^ k₀ = 1 := by
    rw [show k₀ = 2 * (k₀ / 2) by omega, pow_mul]; simp
  rw [hcard, heven_neg, one_mul] at hcast
  have hprod_sq : (∏ j ∈ Finset.Icc 1 k₀, (j : ZMod (p ^ 2)) ^ 2) = (k₀ ! : ZMod (p ^ 2)) ^ 2 := by
    rw [Finset.prod_pow, prod_Icc_cast_eq_factorial]
  rw [hprod_sq] at hcast
  have hcop : Nat.Coprime (k₀ ! ^ 2) (p ^ 2) := by
    apply Nat.Coprime.pow
    apply Nat.Coprime.symm
    exact hp.out.coprime_iff_not_dvd.mpr fun hd => by
      have := prime_dvd_factorial_le hp.out hd; omega
  have hunit : IsUnit ((k₀ ! : ZMod (p ^ 2)) ^ 2) := by
    rw [← Nat.cast_pow]
    exact (ZMod.isUnit_iff_coprime _ _).mpr hcop
  have : (((p - 1).choose k₀ : ZMod (p ^ 2)) * ((p + k₀).choose k₀ : ZMod (p ^ 2))) *
      (k₀ ! : ZMod (p ^ 2)) ^ 2 = 1 * (k₀ ! : ZMod (p ^ 2)) ^ 2 := by
    simpa [one_mul] using hcast
  push_cast
  exact hunit.mul_right_cancel this

theorem centralBinom_zmod_eq (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (k : ℕ) (hk : k ≤ (p - 1) / 2) :
    ((2 * k).choose k : ZMod p) = (-4 : ZMod p) ^ k * (((p - 1) / 2).choose k : ZMod p) := by
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  set m := (p - 1) / 2 with hm_def
  have h2m : 2 * m + 1 = p := by omega
  -- Prove by induction on k that ((2*k).choose k) = (-4)^k * (m.choose k) in ZMod p
  induction k with
  | zero => simp
  | succ k ih =>
    have hk' : k ≤ m := by omega
    have hk1p : k + 1 < p := by omega
    have hk1_ne : ((k + 1 : ℕ) : ZMod p) ≠ 0 := by
      intro h
      have := (ZMod.natCast_eq_zero_iff (k + 1) p).mp h
      have := Nat.le_of_dvd (by omega) this
      omega
    -- (k + 1) * (2*(k+1)).choose (k+1) = 2 * (2*k + 1) * (2*k).choose k
    have hrec1 : (k + 1) * (2 * (k + 1)).choose (k + 1) = 2 * (2 * k + 1) * (2 * k).choose k := by
      have hpos : 0 < k ! * k ! := by positivity
      apply Nat.eq_of_mul_eq_mul_right hpos
      have h1 : (2 * (k + 1)).choose (k + 1) * (k + 1)! * (k + 1)! = (2 * (k + 1))! := by
        have := Nat.choose_mul_factorial_mul_factorial (show k + 1 ≤ 2 * (k + 1) by omega)
        rwa [show 2 * (k + 1) - (k + 1) = k + 1 by omega] at this
      have h2 : (2 * k).choose k * k ! * k ! = (2 * k)! := by
        have := Nat.choose_mul_factorial_mul_factorial (show k ≤ 2 * k by omega)
        rwa [show 2 * k - k = k by omega] at this
      have hfac : (2 * (k + 1))! = (2 * k + 2) * (2 * k + 1) * (2 * k)! := by
        rw [show 2 * (k + 1) = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ]
        ring
      have hfac_k : (k + 1)! = (k + 1) * k ! := Nat.factorial_succ k
      have : (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1) * (k ! * k !)) =
          (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k * (k ! * k !)) := by
        calc
          (k + 1) * ((k + 1) * (2 * (k + 1)).choose (k + 1) * (k ! * k !))
            = (2 * (k + 1)).choose (k + 1) * ((k + 1) * k !) * ((k + 1) * k !) := by ring
          _ = (2 * (k + 1))! := by rw [← hfac_k, h1]
          _ = (2 * k + 2) * (2 * k + 1) * ((2 * k).choose k * k ! * k !) := by rw [hfac, ← h2]
          _ = (k + 1) * (2 * (2 * k + 1) * (2 * k).choose k * (k ! * k !)) := by ring
      exact Nat.eq_of_mul_eq_mul_left (by omega : 0 < k + 1) this
    -- (k + 1) * m.choose (k + 1) = (m - k) * m.choose k
    have hrec2 : (k + 1) * m.choose (k + 1) = (m - k) * m.choose k := by
      have := Nat.choose_succ_right_eq m k
      linarith
    have hc1 := congr_arg (Nat.cast (R := ZMod p)) hrec1
    have hc2 := congr_arg (Nat.cast (R := ZMod p)) hrec2
    push_cast at hc1 hc2
    have hmod_eq : (2 * (k : ZMod p) + 1) = -2 * ((m - k : ℕ) : ZMod p) := by
      rw [Nat.cast_sub hk']
      have hpm : (2 * (m : ZMod p) + 1) = 0 := by
        have := congr_arg (Nat.cast (R := ZMod p)) h2m
        push_cast at this
        simpa using this
      linear_combination hpm
    apply mul_left_cancel₀ hk1_ne
    calc
      ((k + 1 : ℕ) : ZMod p) * ((2 * (k + 1)).choose (k + 1) : ZMod p)
        = (2 * (2 * (k : ZMod p) + 1)) * ((2 * k).choose k : ZMod p) := by
            simpa [Nat.cast_add, Nat.cast_mul, mul_assoc] using hc1
      _ = (2 * (-2 * ((m - k : ℕ) : ZMod p))) * ((-4 : ZMod p) ^ k * (m.choose k : ZMod p)) := by
            rw [hmod_eq, ih hk']
      _ = (-4 : ZMod p) ^ (k + 1) * (((m - k : ℕ) : ZMod p) * (m.choose k : ZMod p)) := by
            rw [pow_succ]; ring
      _ = (-4 : ZMod p) ^ (k + 1) * (((k + 1 : ℕ) : ZMod p) * (m.choose (k + 1) : ZMod p)) := by
            rw [← hc2]; push_cast; ring
      _ = ((k + 1 : ℕ) : ZMod p) * ((-4 : ZMod p) ^ (k + 1) * (m.choose (k + 1) : ZMod p)) := by
            ring

/-! ### Part 3: Quadratic character of `-3` mod `p` (via cyclic units of `ZMod p`) -/

theorem neg_three_pow_half_mod_one (p : ℕ) [hp : Fact p.Prime] (hmod : p % 3 = 1) :
    (-3 : ZMod p) ^ ((p - 1) / 2) = 1 := by
  have hp_ge : 2 ≤ p := hp.out.two_le
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp3 : p ≠ 3 := by intro h; subst h; omega
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
  have hord : orderOf g = p - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
  set u : (ZMod p)ˣ := g ^ ((p - 1) / 3)
  have hu3 : u ^ 3 = 1 := by
    rw [← pow_mul, show (p - 1) / 3 * 3 = p - 1 by omega, ← hord, pow_orderOf_eq_one]
  have hu1 : u ≠ 1 := by
    intro h
    have hdvd : orderOf g ∣ (p - 1) / 3 := orderOf_dvd_of_pow_eq_one h
    rw [hord] at hdvd
    have hle := Nat.le_of_dvd (by omega : 0 < (p - 1) / 3) hdvd
    omega
  set ω : ZMod p := (u : ZMod p)
  have hω3 : ω ^ 3 = 1 := by
    have := congr_arg Units.val hu3
    simpa [ω] using this
  have hω1 : ω ≠ 1 := fun h => hu1 (Units.ext h)
  have hω_quad : ω ^ 2 + ω + 1 = 0 := by
    have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by linear_combination hω3
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω1)
  have hsq : (2 * ω + 1) ^ 2 = (-3 : ZMod p) := by linear_combination 4 * hω_quad
  have hne : (2 * ω + 1 : ZMod p) ≠ 0 := by
    intro h
    have h30 : (3 : ZMod p) = 0 := by
      have : (-3 : ZMod p) = 0 := by rw [← hsq, h]; ring
      linear_combination -this
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h30
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  rw [← hsq, ← pow_mul, show 2 * ((p - 1) / 2) = p - 1 by omega]
  exact ZMod.pow_card_sub_one_eq_one hne

theorem neg_three_pow_half_mod_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hmod : p % 3 = 2) :
    (-3 : ZMod p) ^ ((p - 1) / 2) = -1 := by
  have hp_ge : 2 ≤ p := hp.out.two_le
  have hp3 : p ≠ 3 := by intro h; subst h; omega
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have h3_ne : (-3 : ZMod p) ≠ 0 := by
    intro h
    have h30 : (3 : ZMod p) = 0 := by linear_combination -h
    have hdvd : p ∣ 3 := (ZMod.natCast_eq_zero_iff 3 p).mp h30
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  have h2_ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have hle := Nat.le_of_dvd (by decide) hdvd
    omega
  set x : ZMod p := (-3 : ZMod p) ^ ((p - 1) / 2)
  have hx2 : x ^ 2 = 1 := by
    dsimp [x]
    rw [← pow_mul, show (p - 1) / 2 * 2 = p - 1 by omega]
    exact ZMod.pow_card_sub_one_eq_one h3_ne
  rcases sq_eq_one_iff.mp hx2 with hx1 | hxm1
  · exfalso
    -- If (-3)^((p-1)/2) = 1, then -3 is a square in ZMod p, giving an element of order 3
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := (ZMod p)ˣ)
    have hord : orderOf g = p - 1 := by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, ZMod.card_units]
    set u3 : (ZMod p)ˣ := Units.mk0 (-3 : ZMod p) h3_ne
    obtain ⟨k, hk⟩ := Subgroup.mem_zpowers_iff.mp (hg u3)
    -- u3^((p-1)/2) = 1 => g^(k * (p-1)/2) = 1 => (p-1) | k * (p-1)/2 => 2 | k
    have hu3_pow : u3 ^ ((p - 1) / 2) = 1 := Units.ext (by simpa [u3, x] using hx1)
    have hgk : g ^ (k * (((p - 1) / 2 : ℕ) : ℤ)) = 1 := by
      rw [zpow_mul, hk, zpow_natCast]
      exact hu3_pow
    have hdvd : (orderOf g : ℤ) ∣ k * (((p - 1) / 2 : ℕ) : ℤ) :=
      orderOf_dvd_iff_zpow_eq_one.mpr hgk
    rw [hord] at hdvd
    obtain ⟨t, ht⟩ := hdvd
    have hk_even : 2 ∣ k := by
      refine ⟨t, ?_⟩
      have hpos : (((p - 1) / 2 : ℕ) : ℤ) ≠ 0 := by omega
      have h2m : ((p - 1 : ℕ) : ℤ) = 2 * (((p - 1) / 2 : ℕ) : ℤ) := by omega
      rw [h2m] at ht
      have : (k - 2 * t) * (((p - 1) / 2 : ℕ) : ℤ) = 0 := by linarith
      have := (mul_eq_zero.mp this).resolve_right hpos
      linarith
    obtain ⟨r_exp, rfl⟩ := hk_even
    set r : ZMod p := ((g ^ r_exp : (ZMod p)ˣ) : ZMod p)
    have hr2 : r ^ 2 = -3 := by
      have : (g ^ r_exp) ^ 2 = u3 := by
        rw [← zpow_natCast, ← zpow_mul, show r_exp * (2 : ℕ) = 2 * r_exp by ring, hk]
      have hval := congr_arg Units.val this
      simpa [r, u3] using hval
    set ω : ZMod p := (r - 1) / 2
    have hω_quad : ω ^ 2 + ω + 1 = 0 := by
      dsimp [ω]
      field_simp [h2_ne]
      linear_combination hr2
    have hω3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω_quad
    have hω_ne0 : ω ≠ 0 := by
      intro h; rw [h] at hω3; norm_num at hω3
    have hω_ne1 : ω ≠ 1 := by
      intro h
      rw [h] at hω_quad
      have : (3 : ZMod p) = 0 := by linear_combination hω_quad
      exact h3_ne (by linear_combination -this)
    set w : (ZMod p)ˣ := Units.mk0 ω hω_ne0
    have hw3 : w ^ 3 = 1 := Units.ext (by simpa [w] using hω3)
    have hw1 : w ≠ 1 := fun h => hω_ne1 (congr_arg Units.val h)
    have hord_w : orderOf w = 3 := by
      have hd := orderOf_dvd_of_pow_eq_one hw3
      have hne1 : orderOf w ≠ 1 := mt orderOf_eq_one_iff.mp hw1
      have hle := Nat.le_of_dvd (by decide) hd
      have hpos := orderOf_pos w
      interval_cases h : orderOf w
      · exact absurd rfl hne1
      · norm_num at hd
      · rfl
    have h3dvd : 3 ∣ Fintype.card (ZMod p)ˣ := by
      rw [← hord_w]; exact orderOf_dvd_card
    rw [ZMod.card_units] at h3dvd
    omega
  · exact hxm1

/-! ### Part 4: Zero-derivative polynomial lemma over `ZMod p` -/

theorem coeff_eq_zero_of_derivative_eq_zero {p : ℕ} [hp : Fact p.Prime]
    {P : Polynomial (ZMod p)} (hP : Polynomial.derivative P = 0)
    {n : ℕ} (hn : ¬ p ∣ n) : P.coeff n = 0 := by
  cases n with
  | zero => exact absurd (dvd_zero p) hn
  | succ m =>
    have hcoeff : (Polynomial.derivative P).coeff m = 0 := by rw [hP]; simp
    rw [Polynomial.coeff_derivative] at hcoeff
    have hne : ((m : ZMod p) + 1) ≠ 0 := by
      intro h
      have : ((m + 1 : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_add] using h
      exact hn ((ZMod.natCast_eq_zero_iff (m + 1) p).mp this)
    exact (mul_eq_zero.mp hcoeff).resolve_right hne

theorem eval_eq_sum_dvd_coeffs {p : ℕ} [hp : Fact p.Prime]
    {P : Polynomial (ZMod p)} (hP : Polynomial.derivative P = 0)
    (x : ZMod p) (N : ℕ) (hN : P.natDegree < N) :
    P.eval x = ∑ n ∈ (Finset.range N).filter (p ∣ ·), P.coeff n * x ^ n := by
  rw [Polynomial.eval_eq_sum_range' hN]
  symm
  apply Finset.sum_subset (Finset.filter_subset _ _)
  intro n hn hnot
  simp only [Finset.mem_filter, not_and] at hnot
  have hndvd : ¬ p ∣ n := hnot hn
  rw [coeff_eq_zero_of_derivative_eq_zero hP hndvd, zero_mul]

/-! ### Part 5: Proof of `conjecture_2` ($p \equiv 1 \pmod 3$) via polynomial 3-isogeny -/

theorem sum_inv_Ico_eq_zero (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) :
    ∑ t ∈ Finset.Icc 1 (p - 1), ((t : ZMod p)⁻¹) = 0 := by
  have hp_ge : 2 ≤ p := hp.out.two_le
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  set S : ZMod p := ∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹
  have hrev : S = -S := by
    have hbij : ∑ t ∈ Finset.Icc 1 (p - 1), (t : ZMod p)⁻¹ =
        ∑ t ∈ Finset.Icc 1 (p - 1), ((p - t : ℕ) : ZMod p)⁻¹ := by
      refine Finset.sum_bij (fun t _ => p - t) ?_ ?_ ?_ ?_
      · intro t ht; simp only [Finset.mem_Icc] at ht ⊢; omega
      · intro a ha b hb hab; simp only [Finset.mem_Icc] at ha hb; omega
      · intro b hb; simp only [Finset.mem_Icc] at hb
        refine ⟨p - b, ?_, by omega⟩
        simp only [Finset.mem_Icc]; omega
      · intro t ht
        simp only [Finset.mem_Icc] at ht
        congr 2; omega
    calc
      S = ∑ t ∈ Finset.Icc 1 (p - 1), ((p - t : ℕ) : ZMod p)⁻¹ := hbij
      _ = ∑ t ∈ Finset.Icc 1 (p - 1), -((t : ZMod p)⁻¹) := by
          refine Finset.sum_congr rfl fun t ht => ?_
          simp only [Finset.mem_Icc] at ht
          rw [Nat.cast_sub (by omega : t ≤ p), ZMod.natCast_self, zero_sub, inv_neg]
      _ = -S := by rw [Finset.sum_neg_distrib]
  have h2S : (2 : ZMod p) * S = 0 := by linear_combination hrev
  exact (mul_eq_zero.mp h2S).resolve_left h2ne

/-- Coefficient of `X ^ n` in `X ^ a * (1 - X ^ 3) ^ b` over any commutative ring. -/
theorem coeff_X_pow_mul_one_sub_X_cubed_pow {R : Type*} [CommRing R]
    (a b n : ℕ) :
    (X ^ a * (1 - X ^ 3 : Polynomial R) ^ b).coeff n =
      if a ≤ n ∧ 3 ∣ (n - a) then
        (-1 : R) ^ ((n - a) / 3) * (b.choose ((n - a) / 3) : R)
      else 0 := by
  have hexp : (1 - X ^ 3 : Polynomial R) ^ b =
      ∑ t ∈ Finset.range (b + 1), C ((-1 : R) ^ t * (b.choose t : R)) * X ^ (3 * t) := by
    rw [sub_eq_add_neg, add_comm, add_pow]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [one_pow, mul_one, neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_comm 3 t,
      ← C_1, ← C_neg, ← C_pow, ← C_eq_natCast, C_mul]
    ring
  rw [hexp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ t ∈ Finset.range (b + 1),
      (X ^ a * (C ((-1 : R) ^ t * (b.choose t : R)) * X ^ (3 * t))).coeff n =
        if a + 3 * t = n then (-1 : R) ^ t * (b.choose t : R) else 0 := by
    intro t _
    rw [show X ^ a * (C ((-1 : R) ^ t * (b.choose t : R)) * X ^ (3 * t)) =
        C ((-1 : R) ^ t * (b.choose t : R)) * X ^ (a + 3 * t) by rw [pow_add]; ring]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases heq : a + 3 * t = n
    · simp [heq]
    · simp [heq, Ne.symm heq]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcond
  · obtain ⟨hle, hdvd⟩ := hcond
    set t₀ := (n - a) / 3
    have ht₀ : a + 3 * t₀ = n := by omega
    by_cases htb : t₀ ≤ b
    · rw [Finset.sum_eq_single t₀]
      · simp [ht₀]
      · intro t _ hne
        have : a + 3 * t ≠ n := by omega
        simp [this]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · have hch0 : b.choose t₀ = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_range] at ht
      have : a + 3 * t ≠ n := by omega
      simp [this]
  · apply Finset.sum_eq_zero
    intro t _
    have : a + 3 * t ≠ n := by
      intro heq
      apply hcond
      refine ⟨by omega, ⟨t, by omega⟩⟩
    simp [this]

/-- Key polynomial derivative identity in `Polynomial (ZMod p)`:
for `0 ≤ j ≤ (p - 1) / 2`, the derivative of `X ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)`
equals `-(3 * j + 1) * X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2)`. -/
theorem deriv_isogeny_term_mod_one (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (j : ℕ) (hj : j ≤ (p - 1) / 2) :
    Polynomial.derivative
        ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)) =
      -(C ((3 * j + 1 : ℕ) : ZMod p)) *
        X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2) := by
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hge : 6 * j + 3 ≤ 3 * p := by omega
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow,
    Polynomial.derivative_X, mul_one, Polynomial.derivative_sub, Polynomial.derivative_one,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, zero_sub]
  have hpow1 : (X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) =
      X * X ^ (3 * p - 6 * j - 3) := by
    rw [show 3 * p - 6 * j - 2 = (3 * p - 6 * j - 3) + 1 by omega, _root_.pow_succ']
  have hpow2 : (1 - (X : Polynomial (ZMod p)) ^ 3) ^ (3 * j + 1) =
      (1 - X ^ 3) * (1 - X ^ 3) ^ (3 * j) := by
    rw [_root_.pow_succ']
  have hc_sub : C ((3 * p - 6 * j - 2 : ℕ) : ZMod p) =
      -C (2 * ((3 * j + 1 : ℕ) : ZMod p)) := by
    rw [← C_neg]
    congr 1
    have hnat : (3 * p - 6 * j - 2) + 2 * (3 * j + 1) = 3 * p := by omega
    have hcast := congr_arg (Nat.cast (R := ZMod p)) hnat
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, mul_zero] at hcast
    linear_combination hcast
  rw [show 3 * p - 6 * j - 2 - 1 = 3 * p - 6 * j - 3 by omega,
    show 3 * j + 1 - 1 = 3 * j by omega,
    hc_sub, hpow1, hpow2]
  have hC2 : C (2 * ((3 * j + 1 : ℕ) : ZMod p)) = 2 * C ((3 * j + 1 : ℕ) : ZMod p) := by
    rw [map_mul, map_ofNat]
  rw [hC2, Nat.cast_ofNat, map_ofNat C 3]
  ring

/-- Lucas-theorem pair cancellation at `X ^ p` and `X ^ (4 * p)` for `p ≡ 1 (mod 3)`. -/
theorem coeff_isogeny_pair_p_4p (p : ℕ) [hp : Fact p.Prime] (hmod : p % 3 = 1)
    (j : ℕ) (hj_le : j ≤ (p - 1) / 2) (hj_ne : j ≠ (p - 1) / 3) :
    ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)).coeff p +
      ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1)).coeff (4 * p) = 0 := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hp7 : 7 ≤ p := by have := hp.out.two_le; omega
  set k₀ := (p - 1) / 3 with hk₀_def
  have h3k₀ : 3 * k₀ + 1 = p := by omega
  have hk₀_even : k₀ % 2 = 0 := by omega
  rw [coeff_X_pow_mul_one_sub_X_cubed_pow, coeff_X_pow_mul_one_sub_X_cubed_pow]
  by_cases hjgt : k₀ < j
  · have hle1 : 3 * p - 6 * j - 2 ≤ p := by omega
    have h3d1 : 3 ∣ p - (3 * p - 6 * j - 2) := ⟨2 * (j - k₀), by omega⟩
    have hle2 : 3 * p - 6 * j - 2 ≤ 4 * p := by omega
    have h3d2 : 3 ∣ 4 * p - (3 * p - 6 * j - 2) := ⟨2 * j + k₀ + 1, by omega⟩
    rw [if_pos ⟨hle1, h3d1⟩, if_pos ⟨hle2, h3d2⟩]
    set s := j - k₀ with hs_def
    have ht1 : (p - (3 * p - 6 * j - 2)) / 3 = 2 * s := by omega
    have ht2 : (4 * p - (3 * p - 6 * j - 2)) / 3 = 2 * j + k₀ + 1 := by omega
    rw [ht1, ht2]
    have hsign1 : (-1 : ZMod p) ^ (2 * s) = 1 := by rw [pow_mul]; simp
    have hsign2 : (-1 : ZMod p) ^ (2 * j + k₀ + 1) = -1 := by
      rw [show 2 * j + k₀ + 1 = 2 * (j + k₀ / 2) + 1 by omega, pow_succ, pow_mul]; simp
    rw [hsign1, hsign2, one_mul, neg_one_mul]
    have hsym : (3 * j + 1).choose (2 * j + k₀ + 1) = (3 * j + 1).choose s := by
      rw [← Nat.choose_symm (by omega : s ≤ 3 * j + 1)]
      congr 1; omega
    rw [hsym]
    have h3j1 : 3 * j + 1 = p + 3 * s := by omega
    have h3s_lt : 3 * s < p := by omega
    have h2s_lt : 2 * s < p := by omega
    have hs_lt : s < p := by omega
    have hluc1 : ((p + 3 * s).choose (2 * s) : ZMod p) = ((3 * s).choose (2 * s) : ZMod p) := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + 3 * s) (k := 2 * s) (p := p)
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt h3s_lt, Nat.mod_eq_of_lt h2s_lt,
        Nat.div_eq_of_lt h2s_lt, Nat.choose_zero_right, mul_one] at h
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
    have hluc2 : ((p + 3 * s).choose s : ZMod p) = ((3 * s).choose s : ZMod p) := by
      have h := Choose.choose_modEq_choose_mod_mul_choose_div_nat (n := p + 3 * s) (k := s) (p := p)
      rw [Nat.add_mod_left, Nat.mod_eq_of_lt h3s_lt, Nat.mod_eq_of_lt hs_lt,
        Nat.div_eq_of_lt hs_lt, Nat.choose_zero_right, mul_one] at h
      exact (ZMod.natCast_eq_natCast_iff _ _ p).mpr h
    rw [h3j1, hluc1, hluc2]
    have hsym2 : (3 * s).choose (2 * s) = (3 * s).choose s := by
      rw [← Nat.choose_symm (by omega : s ≤ 3 * s)]
      congr 1; omega
    rw [hsym2]
    ring
  · have hjlt : j < k₀ := by omega
    have hgt1 : p < 3 * p - 6 * j - 2 := by omega
    have hnot1 : ¬ (3 * p - 6 * j - 2 ≤ p ∧ 3 ∣ p - (3 * p - 6 * j - 2)) :=
      fun ⟨h1, _⟩ => Nat.not_le.mpr hgt1 h1
    rw [if_neg hnot1, zero_add]
    split_ifs with hcond2
    · have hbig : 3 * j + 1 < (4 * p - (3 * p - 6 * j - 2)) / 3 := by omega
      rw [Nat.choose_eq_zero_of_lt hbig, Nat.cast_zero, mul_zero]
    · rfl

/-- Core vanishing sum for `p ≡ 1 (mod 3)`:
`∑_{k ≤ (p-1)/2, k ≠ (p-1)/3} C(2k, k) / (3k + 1) = 0` in `ZMod p`. -/
theorem sum_centralBinom_div_three_mul_add_one_mod_one (p : ℕ) [hp : Fact p.Prime]
    (hmod : p % 3 = 1) :
    ∑ k ∈ (Finset.range ((p - 1) / 2 + 1)).filter (· ≠ (p - 1) / 3),
        ((2 * k).choose k : ZMod p) / (3 * k + 1 : ZMod p) = 0 := by
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp3 : p ≠ 3 := by intro h; subst h; omega
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hp7 : 7 ≤ p := by
    have := hp.out.two_le; omega
  set m := (p - 1) / 2 with hm_def
  set k₀ := (p - 1) / 3 with hk₀_def
  have h3k₀ : 3 * k₀ + 1 = p := by omega
  have h2m : 2 * m + 1 = p := by omega
  have hk₀_le : k₀ ≤ m := by omega
  have hk₀_even : k₀ % 2 = 0 := by omega
  have hmk₀ : 3 * (m - k₀) = m := by omega
  have hneg27 : (-27 : ZMod p) ^ (m - k₀) = 1 := by
    have h1 : (-27 : ZMod p) ^ (m - k₀) = (-3 : ZMod p) ^ m := by
      rw [show (-27 : ZMod p) = (-3 : ZMod p) ^ 3 by ring, ← pow_mul, hmk₀]
    rw [h1]
    exact neg_three_pow_half_mod_one p hmod
  -- First rewrite C(2k, k) = (-4)^k * C(m, k)
  have hrew_sum :
      ∑ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
          ((2 * k).choose k : ZMod p) / (3 * k + 1 : ZMod p) =
        ∑ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
          (-4 : ZMod p) ^ k * (m.choose k : ZMod p) / (3 * k + 1 : ZMod p) := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rw [centralBinom_zmod_eq p hp2 k (by omega)]
  rw [hrew_sum]
  -- Define polynomials tilde_A and tilde_B in Polynomial (ZMod p)
  set c₀ : ZMod p := (m.choose k₀ : ZMod p) * (4 : ZMod p) ^ k₀ * (-27 : ZMod p) ^ (m - k₀)
  have hc₀_eq : c₀ = (-4 : ZMod p) ^ k₀ * (m.choose k₀ : ZMod p) := by
    dsimp [c₀]
    rw [hneg27, mul_one, show (-4 : ZMod p) ^ k₀ = (4 : ZMod p) ^ k₀ by
      rw [show (-4 : ZMod p) = (-1) * 4 by ring, mul_pow,
        show k₀ = 2 * (k₀ / 2) by omega, pow_mul]; simp]
    ring
  let tA1 : Polynomial (ZMod p) :=
    ∑ j ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
      C (-(m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j) /
        (3 * (j : ZMod p) + 1)) *
      (X ^ (3 * p - 6 * j - 2) * (1 - X ^ 3) ^ (3 * j + 1))
  let tA0 : Polynomial (ZMod p) :=
    C c₀ * ∑ t ∈ Finset.Icc 1 (p - 1), C ((t : ZMod p)⁻¹) * X ^ (p + 3 * t)
  let tA : Polynomial (ZMod p) := tA1 + tA0
  let tB : Polynomial (ZMod p) :=
    ∑ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
      C ((-4 : ZMod p) ^ k * (m.choose k : ZMod p) / (3 * (k : ZMod p) + 1)) *
      (X ^ (3 * k + 1 + 3 * p) + 2 * X ^ (3 * k + 1))
  -- Helper: 3*j + 1 ≠ 0 in ZMod p when j ≤ m and j ≠ k₀
  have h3j_ne : ∀ j, j ≤ m → j ≠ k₀ → (3 * (j : ZMod p) + 1) ≠ 0 := by
    intro j hj hne h0
    have h0' : ((3 * j + 1 : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_add, Nat.cast_mul] using h0
    have hdvd : p ∣ 3 * j + 1 := (ZMod.natCast_eq_zero_iff (3 * j + 1) p).mp h0'
    obtain ⟨q, hq⟩ := hdvd
    have hq_lt : q < 2 := by nlinarith
    have hq_pos : 0 < q := by nlinarith
    have hq1 : q = 1 := by omega
    subst hq1
    omega
  -- Step A: Show derivative tA = derivative tB
  have hderiv_eq : Polynomial.derivative tA = Polynomial.derivative tB := by
    -- Compute derivative tA1
    have hdA1 : Polynomial.derivative tA1 =
        ∑ j ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
          C ((m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j)) *
          (X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2)) := by
      dsimp [tA1]
      rw [map_sum]
      refine Finset.sum_congr rfl fun j hj => ?_
      simp only [Finset.mem_filter, Finset.mem_range] at hj
      rw [Polynomial.derivative_C_mul, deriv_isogeny_term_mod_one p hp2 j (by omega)]
      have hne := h3j_ne j (by omega) hj.2
      have hCcast : (C ((3 * j + 1 : ℕ) : ZMod p) : Polynomial (ZMod p)) =
          C (3 * (j : ZMod p) + 1) := by
        push_cast; rfl
      rw [hCcast]
      have hcancel : (-(m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j) /
          (3 * (j : ZMod p) + 1)) * (-(3 * (j : ZMod p) + 1)) =
          (m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j) := by
        field_simp [hne]
      calc
        C (-(m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j) /
            (3 * (j : ZMod p) + 1)) *
          (-C (3 * (j : ZMod p) + 1) * X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) *
            (X ^ 3 + 2))
          = C ((-(m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j) /
              (3 * (j : ZMod p) + 1)) * (-(3 * (j : ZMod p) + 1))) *
            (X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2)) := by
              rw [map_mul, map_neg]; ring
        _ = C ((m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j)) *
            (X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2)) := by
              rw [hcancel]
    -- Compute derivative tA0 using geometric series:
    -- derivative tA0 = C c₀ * (X^(p-1) * (1 - X^3)^(p-1) * (X^3 + 2) - 2 * X^(p-1) - X^(4*p - 1))
    have hdA0 : Polynomial.derivative tA0 =
        C c₀ * (X ^ (p - 1) * (1 - X ^ 3) ^ (p - 1) * (X ^ 3 + 2) -
          2 * X ^ (p - 1) - X ^ (4 * p - 1)) := by
      dsimp [tA0]
      rw [Polynomial.derivative_C_mul, map_sum]
      have hterm_d : ∀ t ∈ Finset.Icc 1 (p - 1),
          Polynomial.derivative (C ((t : ZMod p)⁻¹) * (X : Polynomial (ZMod p)) ^ (p + 3 * t)) =
            3 * X ^ (p + 3 * t - 1) := by
        intro t ht
        simp only [Finset.mem_Icc] at ht
        rw [Polynomial.derivative_C_mul, Polynomial.derivative_pow, Polynomial.derivative_X,
          mul_one, ← mul_assoc, ← C_mul]
        have ht_ne : (t : ZMod p) ≠ 0 := by
          intro h
          have hd := (ZMod.natCast_eq_zero_iff t p).mp h
          have := Nat.le_of_dvd (by omega) hd
          omega
        have hcoef : (t : ZMod p)⁻¹ * ((p + 3 * t : ℕ) : ZMod p) = 3 := by
          push_cast
          rw [ZMod.natCast_self, zero_add]
          field_simp [ht_ne]
        rw [hcoef, map_ofNat]
      rw [Finset.sum_congr rfl hterm_d, ← Finset.mul_sum]
      congr 1
      -- Cancel nonzero factor (1 - X^3) in the integral domain Polynomial (ZMod p)
      have h1X3_ne : (1 - (X : Polynomial (ZMod p)) ^ 3) ≠ 0 := by
        intro h
        have := congr_arg (Polynomial.eval 0) h
        simp at this
      apply mul_left_cancel₀ h1X3_ne
      -- LHS: (1 - X^3) * (3 * sum_{t=1}^{p-1} X^{p + 3t - 1}) = 3 * (X^{p+2} - X^{4p - 1})
      have hgeom : (1 - (X : Polynomial (ZMod p)) ^ 3) *
          ∑ t ∈ Finset.Icc 1 (p - 1), X ^ (p + 3 * t - 1) =
          X ^ (p + 2) - X ^ (4 * p - 1) := by
        have hgen : ∀ N : ℕ, 1 ≤ N →
            (1 - (X : Polynomial (ZMod p)) ^ 3) *
              ∑ t ∈ Finset.Icc 1 N, X ^ (p + 3 * t - 1) =
              X ^ (p + 2) - X ^ (p + 3 * N + 2) := by
          intro N hN
          induction N with
          | zero => omega
          | succ n ih =>
            by_cases hn0 : n = 0
            · subst hn0
              simp only [Nat.zero_add, Finset.Icc_self, Finset.sum_singleton]
              rw [show p + 3 * 1 - 1 = p + 2 by omega, show p + 3 * 1 + 2 = p + 5 by omega]
              ring
            · rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
              rw [Finset.sum_insert (by simp), mul_add, ih (by omega)]
              rw [show p + 3 * (n + 1) - 1 = p + 3 * n + 2 by omega,
                show p + 3 * (n + 1) + 2 = (p + 3 * n + 2) + 3 by omega]
              ring
        have hres := hgen (p - 1) (by omega)
        rw [show p + 3 * (p - 1) + 2 = 4 * p - 1 by omega] at hres
        exact hres
      have hfrob : (1 - (X : Polynomial (ZMod p)) ^ 3) ^ p = 1 - X ^ (3 * p) := by
        have h := sub_pow_char (1 : Polynomial (ZMod p)) (X ^ 3)
        rw [one_pow, ← pow_mul] at h
        exact h
      have hpow_p : (1 - (X : Polynomial (ZMod p)) ^ 3) * (1 - X ^ 3) ^ (p - 1) =
          1 - X ^ (3 * p) := by
        rw [← _root_.pow_succ', show p - 1 + 1 = p by omega, hfrob]
      calc
        ((1 : Polynomial (ZMod p)) - X ^ 3) * (3 * ∑ t ∈ Finset.Icc 1 (p - 1), X ^ (p + 3 * t - 1))
          = 3 * (((1 : Polynomial (ZMod p)) - X ^ 3) * ∑ t ∈ Finset.Icc 1 (p - 1), X ^ (p + 3 * t - 1)) := by ring
        _ = 3 * (X ^ (p + 2) - X ^ (4 * p - 1)) := by rw [hgeom]
        _ = X ^ (p - 1) * ((1 : Polynomial (ZMod p)) - X ^ (3 * p)) * (X ^ 3 + 2) -
            ((1 : Polynomial (ZMod p)) - X ^ 3) * (2 * X ^ (p - 1) + X ^ (4 * p - 1)) := by
            have e1 : (X : Polynomial (ZMod p)) ^ (p + 2) = X ^ (p - 1) * X ^ 3 := by
              rw [← pow_add, show p - 1 + 3 = p + 2 by omega]
            have e2 : (X : Polynomial (ZMod p)) ^ (4 * p - 1) = X ^ (p - 1) * X ^ (3 * p) := by
              rw [← pow_add, show p - 1 + 3 * p = 4 * p - 1 by omega]
            rw [e1, e2]; ring
        _ = ((1 : Polynomial (ZMod p)) - X ^ 3) * (X ^ (p - 1) * (1 - X ^ 3) ^ (p - 1) * (X ^ 3 + 2) -
            2 * X ^ (p - 1) - X ^ (4 * p - 1)) := by
            rw [← hpow_p]; ring
    -- Combine hdA1 + hdA0 into full binomial expansion of (4 (1 - X^3)^3 - 27 X^6)^m
    have hfull :
        ∑ j ∈ Finset.range (m + 1),
          C ((m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j)) *
          (X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2)) =
        (1 - 4 * X ^ 3) ^ m * (X ^ (3 * p) + 2) := by
      have hsum_eq :
          ∑ j ∈ Finset.range (m + 1),
            C ((m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j)) *
            (X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2)) =
          (X ^ 3 + 2) *
            ∑ j ∈ Finset.range (m + 1),
              (4 * (1 - X ^ 3) ^ 3) ^ j * ((-27 : Polynomial (ZMod p)) * X ^ 6) ^ (m - j) *
                (m.choose j : Polynomial (ZMod p)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j hj => ?_
        simp only [Finset.mem_range] at hj
        have hexp : 6 * (m - j) = 3 * p - 6 * j - 3 := by omega
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, hexp, C_mul, C_mul, C_pow, C_pow,
          C_eq_natCast, map_ofNat, map_neg, map_ofNat]
        ring
      rw [hsum_eq, ← add_pow]
      have hpoly_id : 4 * (1 - (X : Polynomial (ZMod p)) ^ 3) ^ 3 + (-27) * X ^ 6 =
          (1 - 4 * X ^ 3) * (X ^ 3 + 2) ^ 2 := by ring
      rw [hpoly_id, mul_pow, ← pow_mul]
      have h2m1 : 2 * m + 1 = p := h2m
      have hfrob2 : (X ^ 3 + (2 : Polynomial (ZMod p))) ^ p = X ^ (3 * p) + 2 := by
        have h := add_pow_char ((X : Polynomial (ZMod p)) ^ 3) (2 : Polynomial (ZMod p)) p
        rw [← pow_mul] at h
        have h2p : (2 : Polynomial (ZMod p)) ^ p = 2 := by
          rw [← C_ofNat, ← C_pow, ZMod.pow_card, C_ofNat]
        rw [h2p] at h
        exact h
      calc
        ((X : Polynomial (ZMod p)) ^ 3 + 2) * (((1 : Polynomial (ZMod p)) - 4 * X ^ 3) ^ m * (X ^ 3 + 2) ^ (2 * m))
          = ((1 : Polynomial (ZMod p)) - 4 * X ^ 3) ^ m * (X ^ 3 + 2) ^ (2 * m + 1) := by rw [pow_succ]; ring
        _ = ((1 : Polynomial (ZMod p)) - 4 * X ^ 3) ^ m * (X ^ (3 * p) + 2) := by rw [h2m1, hfrob2]
    -- Split hfull at k₀
    have hk₀_mem : k₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
    have hsplit_full :
        ∑ j ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
          C ((m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j)) *
          (X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2)) +
        C c₀ * (X ^ (p - 1) * (1 - X ^ 3) ^ (p - 1) * (X ^ 3 + 2)) =
        (1 - 4 * X ^ 3) ^ m * (X ^ (3 * p) + 2) := by
      rw [← hfull]
      have herase := Finset.add_sum_erase (Finset.range (m + 1))
        (fun j => C ((m.choose j : ZMod p) * (4 : ZMod p) ^ j * (-27 : ZMod p) ^ (m - j)) *
          (X ^ (3 * p - 6 * j - 3) * (1 - X ^ 3) ^ (3 * j) * (X ^ 3 + 2))) hk₀_mem
      rw [show 3 * p - 6 * k₀ - 3 = p - 1 by omega, show 3 * k₀ = p - 1 by omega] at herase
      have hfilt : (Finset.range (m + 1)).filter (· ≠ k₀) = (Finset.range (m + 1)).erase k₀ := by
        ext x; simp [and_comm]
      rw [hfilt, add_comm]
      exact herase
    -- Compute derivative tB
    have hdB : Polynomial.derivative tB =
        (1 - 4 * X ^ 3) ^ m * (X ^ (3 * p) + 2) -
          C c₀ * (2 * X ^ (p - 1) + X ^ (4 * p - 1)) := by
      dsimp [tB]
      rw [map_sum]
      have hterm_b : ∀ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
          Polynomial.derivative
            (C ((-4 : ZMod p) ^ k * (m.choose k : ZMod p) / (3 * (k : ZMod p) + 1)) *
              (X ^ (3 * k + 1 + 3 * p) + 2 * X ^ (3 * k + 1))) =
          C ((-4 : ZMod p) ^ k * (m.choose k : ZMod p)) *
            (X ^ (3 * k) * (X ^ (3 * p) + 2)) := by
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        have hne := h3j_ne k (by omega) hk.2
        rw [Polynomial.derivative_C_mul, derivative_add, derivative_mul, derivative_ofNat, zero_mul,
          zero_add, derivative_pow, derivative_pow, derivative_X, mul_one, mul_one]
        have hcoef1 : ((3 * k + 1 + 3 * p : ℕ) : ZMod p) = 3 * (k : ZMod p) + 1 := by
          push_cast; simp
        have hcoef2 : ((3 * k + 1 : ℕ) : ZMod p) = 3 * (k : ZMod p) + 1 := by
          push_cast; rfl
        rw [hcoef1, hcoef2, show 3 * k + 1 + 3 * p - 1 = 3 * k + 3 * p by omega,
          show 3 * k + 1 - 1 = 3 * k by omega, pow_add]
        have hfac : C (3 * (k : ZMod p) + 1) * (X ^ (3 * k) * X ^ (3 * p)) +
            2 * (C (3 * (k : ZMod p) + 1) * X ^ (3 * k)) =
            C (3 * (k : ZMod p) + 1) * (X ^ (3 * k) * (X ^ (3 * p) + 2)) := by ring
        rw [hfac, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hne]
      rw [Finset.sum_congr rfl hterm_b]
      have hbin : (1 - 4 * (X : Polynomial (ZMod p)) ^ 3) ^ m * (X ^ (3 * p) + 2) =
          ∑ k ∈ Finset.range (m + 1),
            C ((-4 : ZMod p) ^ k * (m.choose k : ZMod p)) *
              (X ^ (3 * k) * (X ^ (3 * p) + 2)) := by
        rw [sub_eq_add_neg, add_comm, add_pow, Finset.sum_mul]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [one_pow, mul_one, show -(4 * (X : Polynomial (ZMod p)) ^ 3) = C (-4 : ZMod p) * X ^ 3 by
          rw [map_neg, map_ofNat]; ring]
        rw [mul_pow, ← C_pow, ← pow_mul, mul_comm 3 k, C_mul, C_eq_natCast]
        ring
      rw [hbin]
      have hfilt : (Finset.range (m + 1)).filter (· ≠ k₀) = (Finset.range (m + 1)).erase k₀ := by
        ext x; simp [and_comm]
      rw [hfilt, Finset.sum_erase_eq_sub hk₀_mem, ← hc₀_eq]
      rw [show 3 * k₀ = p - 1 by omega]
      have e4 : (X : Polynomial (ZMod p)) ^ (p - 1) * X ^ (3 * p) = X ^ (4 * p - 1) := by
        rw [← pow_add, show p - 1 + 3 * p = 4 * p - 1 by omega]
      linear_combination -C c₀ * e4
    -- Now derivative (tA1 + tA0) = derivative tB!
    dsimp [tA]
    rw [derivative_add, hdA1, hdA0, hdB]
    linear_combination hsplit_full
  -- Step B: tA.eval 1 = 0
  have htA_eval1 : tA.eval 1 = 0 := by
    dsimp [tA, tA1, tA0]
    rw [eval_add, eval_finsetSum, eval_mul, eval_C, eval_finsetSum]
    have h1 : ∑ x ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
        eval 1 (C (-(m.choose x : ZMod p) * 4 ^ x * (-27) ^ (m - x) / (3 * ↑x + 1)) *
          (X ^ (3 * p - 6 * x - 2) * (1 - X ^ 3) ^ (3 * x + 1))) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      simp [zero_pow (by omega : 3 * j + 1 ≠ 0)]
    have h2 : ∑ t ∈ Finset.Icc 1 (p - 1),
        eval 1 (C ((t : ZMod p)⁻¹) * X ^ (p + 3 * t)) = 0 := by
      have : ∀ t ∈ Finset.Icc 1 (p - 1),
          eval 1 (C ((t : ZMod p)⁻¹) * X ^ (p + 3 * t)) = (t : ZMod p)⁻¹ := by
        intro t _; simp
      rw [Finset.sum_congr rfl this]
      exact sum_inv_Ico_eq_zero p hp2
    rw [h1, h2, mul_zero, add_zero]
  -- Step C: Show (tA - tB).eval 1 = 0 by checking all multiples of p in the support!
  have hdiff_deriv : Polynomial.derivative (tA - tB) = 0 := by
    rw [derivative_sub, hderiv_eq, sub_self]
  -- Upper bound on natDegree of tA - tB: < 5 * p
  have hdeg_lt : (tA - tB).natDegree < 5 * p := by
    -- Show coeff n = 0 for all n ≥ 5 * p
    by_contra hge
    push Not at hge
    have hne : (tA - tB).coeff (tA - tB).natDegree ≠ 0 := by
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h0
      rw [h0, natDegree_zero] at hge
      omega
    have hzero : (tA - tB).coeff (tA - tB).natDegree = 0 := by
      set N := (tA - tB).natDegree
      have hN : 5 * p ≤ N := hge
      rw [coeff_sub]
      have hcA1 : tA1.coeff N = 0 := by
        dsimp [tA1]
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro j hj
        simp only [Finset.mem_filter, Finset.mem_range] at hj
        rw [coeff_C_mul, coeff_X_pow_mul_one_sub_X_cubed_pow]
        split_ifs with hc
        · have hbig : 3 * j + 1 < (N - (3 * p - 6 * j - 2)) / 3 := by omega
          rw [Nat.choose_eq_zero_of_lt hbig, Nat.cast_zero, mul_zero, mul_zero]
        · ring
      have hcA0 : tA0.coeff N = 0 := by
        dsimp [tA0]
        rw [coeff_C_mul, finsetSum_coeff]
        have : ∑ t ∈ Finset.Icc 1 (p - 1),
            (C ((t : ZMod p)⁻¹) * (X : Polynomial (ZMod p)) ^ (p + 3 * t)).coeff N = 0 := by
          apply Finset.sum_eq_zero
          intro t ht
          simp only [Finset.mem_Icc] at ht
          rw [coeff_C_mul_X_pow, if_neg (by omega)]
        rw [this, mul_zero]
      have hcB : tB.coeff N = 0 := by
        dsimp [tB]
        rw [finsetSum_coeff]
        apply Finset.sum_eq_zero
        intro k hk
        simp only [Finset.mem_filter, Finset.mem_range] at hk
        rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X_pow,
          if_neg (by omega), if_neg (by omega)]
        ring
      dsimp [tA]
      rw [coeff_add, hcA1, hcA0, hcB]; ring
    exact hne hzero
  -- Check coeff n of tA0 and tB at any multiple n of p!
  have hcA0_dvd : ∀ n, p ∣ n → tA0.coeff n = 0 := by
    intro n hn
    dsimp [tA0]
    rw [coeff_C_mul, finsetSum_coeff]
    have : ∑ t ∈ Finset.Icc 1 (p - 1),
        (C ((t : ZMod p)⁻¹) * (X : Polynomial (ZMod p)) ^ (p + 3 * t)).coeff n = 0 := by
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_Icc] at ht
      rw [coeff_C_mul_X_pow]
      split_ifs with heq
      · exfalso
        have hd3t : p ∣ 3 * t := by
          have : p ∣ p + 3 * t := by rwa [← heq]
          exact (Nat.dvd_add_right (dvd_refl p)).mp this
        rcases hp.out.dvd_mul.mp hd3t with h3 | ht'
        · have := Nat.le_of_dvd (by decide) h3; omega
        · have := Nat.le_of_dvd (by omega) ht'; omega
      · rfl
    rw [this, mul_zero]
  have hcB_dvd : ∀ n, p ∣ n → tB.coeff n = 0 := by
    intro n hn
    dsimp [tB]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X_pow]
    have hndvd : ¬ p ∣ (3 * k + 1) := by
      intro hd
      have h0 : (3 * (k : ZMod p) + 1) = 0 := by
        have := (ZMod.natCast_eq_zero_iff (3 * k + 1) p).mpr hd
        simpa [Nat.cast_add, Nat.cast_mul] using this
      exact h3j_ne k (by omega) hk.2 h0
    have hne1 : 3 * k + 1 + 3 * p ≠ n := by
      intro heq
      apply hndvd
      have : p ∣ 3 * k + 1 + 3 * p := by rwa [heq]
      exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_refl p) 3)).mp this
    have hne2 : 3 * k + 1 ≠ n := by
      intro heq; apply hndvd; rwa [heq]
    rw [if_neg (Ne.symm hne1), if_neg (Ne.symm hne2)]
    ring
  -- Check coeff n of tA1 at any multiple n of p: nonzero only at n = p and n = 4 * p,
  -- and tA1.coeff p + tA1.coeff (4 * p) = 0 by Lucas's theorem!
  have hcA1_other : ∀ n, n < 5 * p → p ∣ n → n ≠ p → n ≠ 4 * p → tA1.coeff n = 0 := by
    intro n hlt hdvd hnp hn4p
    obtain ⟨r, rfl⟩ := hdvd
    have hr_cases : r = 0 ∨ r = 2 ∨ r = 3 := by
      have hr5 : r < 5 := by nlinarith
      have hr1 : r ≠ 1 := fun h => hnp (by rw [h, mul_one])
      have hr4 : r ≠ 4 := fun h => hn4p (by rw [h, mul_comm])
      omega
    dsimp [tA1]
    rw [finsetSum_coeff]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [coeff_C_mul, coeff_X_pow_mul_one_sub_X_cubed_pow]
    split_ifs with hcond
    · exfalso
      obtain ⟨hle, h3d⟩ := hcond
      -- n - (3*p - 6*j - 2) ≡ p*r - (-2) ≡ r + 2 (mod 3) since p ≡ 1 (mod 3)!
      rcases hr_cases with rfl | rfl | rfl
      · omega
      · omega
      · omega
    · ring
  have hcA1_sum_p_4p : tA1.coeff p + tA1.coeff (4 * p) = 0 := by
    dsimp [tA1]
    rw [finsetSum_coeff, finsetSum_coeff, ← Finset.sum_add_distrib]
    apply Finset.sum_eq_zero
    intro j hj
    simp only [Finset.mem_filter, Finset.mem_range] at hj
    rw [coeff_C_mul, coeff_C_mul, ← mul_add,
      coeff_isogeny_pair_p_4p p hmod j (by omega) hj.2, mul_zero]
  -- Combine via eval_eq_sum_dvd_coeffs
  have heval_diff : (tA - tB).eval 1 = 0 := by
    rw [eval_eq_sum_dvd_coeffs hdiff_deriv 1 (5 * p) hdeg_lt]
    have hsub : (Finset.range (5 * p)).filter (p ∣ ·) ⊇ ({p, 4 * p} : Finset ℕ) := by
      intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      simp only [Finset.mem_filter, Finset.mem_range]
      rcases hx with hx1 | hx2
      · rw [hx1]; exact ⟨by omega, dvd_refl p⟩
      · rw [hx2]; exact ⟨by omega, dvd_mul_left p 4⟩
    have hzero_out : ∀ n ∈ (Finset.range (5 * p)).filter (p ∣ ·),
        n ∉ ({p, 4 * p} : Finset ℕ) → (tA - tB).coeff n * (1 : ZMod p) ^ n = 0 := by
      intro n hn hnot
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
      dsimp [tA]
      rw [coeff_sub, coeff_add, hcA1_other n hn.1 hn.2 hnot.1 hnot.2, hcA0_dvd n hn.2,
        hcB_dvd n hn.2]
      ring
    rw [← Finset.sum_subset hsub hzero_out]
    rw [Finset.sum_pair (by omega : p ≠ 4 * p)]
    simp only [one_pow, mul_one]
    dsimp [tA]
    rw [coeff_sub, coeff_sub, coeff_add, coeff_add, hcA0_dvd p (dvd_refl p),
      hcA0_dvd (4 * p) (dvd_mul_left p 4), hcB_dvd p (dvd_refl p),
      hcB_dvd (4 * p) (dvd_mul_left p 4)]
    linear_combination hcA1_sum_p_4p
  -- Finally, tB.eval 1 = 3 * (target sum), and tA.eval 1 = 0, (tA - tB).eval 1 = 0!
  have htB_eval1 : tB.eval 1 = 0 := by
    rw [eval_sub, htA_eval1, zero_sub, neg_eq_zero] at heval_diff
    exact heval_diff
  have htB_eq : tB.eval 1 =
      (3 : ZMod p) * ∑ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
        (-4 : ZMod p) ^ k * (m.choose k : ZMod p) / (3 * (k : ZMod p) + 1) := by
    dsimp [tB]
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    simp
    ring
  rw [htB_eq] at htB_eval1
  have h3_ne : (3 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
    have := Nat.le_of_dvd (by decide) hd
    omega
  exact (mul_eq_zero.mp htB_eval1).resolve_left h3_ne

/-- Main theorem for `OEIS/208425.lean` `conjecture_2` ($p \equiv 1 \pmod 3$). -/
theorem sum_trinomialTerm_mod_p_sq_of_mod_three_eq_one (p : ℕ) (hp : p.Prime)
    (hmod : p % 3 = 1) :
    (∑ k ∈ Finset.range p, trinomialTerm k) % (p ^ 2) =
      ((2 * (p - 1) / 3).choose ((p - 1) / 3)) % (p ^ 2) := by
  have : Fact p.Prime := ⟨hp⟩
  have hp_ge : 2 ≤ p := hp.two_le
  have hp2 : p ≠ 2 := by intro h; subst h; omega
  have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
  rw [sum_trinomialTerm_eq_hockeyStick p hp_odd]
  set m := (p - 1) / 2
  set k₀ := (p - 1) / 3
  have hk₀_mem : k₀ ∈ Finset.range (m + 1) := Finset.mem_range.mpr (by omega)
  have h2k₀ : 2 * (p - 1) / 3 = 2 * k₀ := by omega
  rw [h2k₀]
  rw [← ZMod.natCast_eq_natCast_iff']
  have hsplit : ∑ k ∈ Finset.range (m + 1), hockeyTerm p k =
      hockeyTerm p k₀ + ∑ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀), hockeyTerm p k := by
    have hfilt : (Finset.range (m + 1)).filter (· ≠ k₀) = (Finset.range (m + 1)).erase k₀ := by
      ext x; simp [and_comm]
    rw [hfilt, Finset.add_sum_erase _ _ hk₀_mem]
  rw [hsplit, Nat.cast_add, hockeyTerm_mod_p_sq_at_k0 p hmod]
  suffices hrest : ((∑ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀), hockeyTerm p k : ℕ) :
      ZMod (p ^ 2)) = 0 by
    rw [hrest, add_zero]
  rw [ZMod.natCast_eq_zero_iff]
  have h3k_ndvd : ∀ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀), ¬ p ∣ (3 * k + 1) := by
    intro k hk hd
    simp only [Finset.mem_filter, Finset.mem_range] at hk
    obtain ⟨q, hq⟩ := hd
    have h3k_lt : 3 * k + 1 < 2 * p := by omega
    have hq_pos : 0 < q := by
      by_contra h0; have : q = 0 := by omega
      subst this; omega
    have hq_lt : q < 2 := by nlinarith
    have hq1 : q = 1 := by omega
    subst hq1; omega
  have hdiv_all : ∀ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
      hockeyTerm p k = p * (hockeyTerm p k / p) := by
    intro k hk
    have hd := (hockeyTerm_div_p_zmod p hp2 k (by
      simp only [Finset.mem_filter, Finset.mem_range] at hk; omega) (h3k_ndvd k hk)).1
    exact (Nat.mul_div_cancel' hd).symm
  rw [Finset.sum_congr rfl hdiv_all, ← Finset.mul_sum, sq]
  apply mul_dvd_mul_left
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  have hterm_z : ∀ k ∈ (Finset.range (m + 1)).filter (· ≠ k₀),
      ((hockeyTerm p k / p : ℕ) : ZMod p) =
        ((2 * k).choose k : ZMod p) / (3 * k + 1 : ZMod p) := by
    intro k hk
    exact (hockeyTerm_div_p_zmod p hp2 k (by
      simp only [Finset.mem_filter, Finset.mem_range] at hk; omega) (h3k_ndvd k hk)).2
  rw [Finset.sum_congr rfl hterm_z]
  exact sum_centralBinom_div_three_mul_add_one_mod_one p hmod

/-! ### Part 6: Proof of `conjecture_3` ($p \equiv 2 \pmod 3$) via polynomial 3-isogeny -/

/-- Exact rational/modular Beta recurrence:
`(∑_{k=0}^n (-1)^k C(n, k) / (3k + 1)) * ∏_{j=1}^n ((3j + 1) / (3j)) = 1` in `ZMod p`. -/
theorem beta_sum_mul_prod_eq_one {p : ℕ} [hp : Fact p.Prime] (n : ℕ)
    (h1 : ∀ j ≤ n, (3 * (j : ZMod p) + 1) ≠ 0)
    (h2 : ∀ j ∈ Finset.Icc 1 n, (3 * (j : ZMod p)) ≠ 0) :
    (∑ k ∈ Finset.range (n + 1), (-1 : ZMod p) ^ k * (n.choose k : ZMod p) /
        (3 * (k : ZMod p) + 1)) *
      (∏ j ∈ Finset.Icc 1 n, ((3 * (j : ZMod p) + 1) / (3 * (j : ZMod p)))) = 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    have h1' : ∀ j ≤ n, (3 * (j : ZMod p) + 1) ≠ 0 := fun j hj => h1 j (by omega)
    have h2' : ∀ j ∈ Finset.Icc 1 n, (3 * (j : ZMod p)) ≠ 0 := by
      intro j hj; apply h2; simp only [Finset.mem_Icc] at hj ⊢; omega
    have hstep :
        (3 * ((n + 1 : ℕ) : ZMod p) + 1) *
          (∑ k ∈ Finset.range (n + 2), (-1 : ZMod p) ^ k * ((n + 1).choose k : ZMod p) /
            (3 * (k : ZMod p) + 1)) =
        (3 * ((n + 1 : ℕ) : ZMod p)) *
          (∑ k ∈ Finset.range (n + 1), (-1 : ZMod p) ^ k * (n.choose k : ZMod p) /
            (3 * (k : ZMod p) + 1)) := by
      rw [Finset.mul_sum, Finset.mul_sum]
      have hterm : ∀ k ∈ Finset.range (n + 2),
          (3 * ((n + 1 : ℕ) : ZMod p) + 1) *
            ((-1 : ZMod p) ^ k * ((n + 1).choose k : ZMod p) / (3 * (k : ZMod p) + 1)) =
          (-1 : ZMod p) ^ k * ((n + 1).choose k : ZMod p) +
            (3 * ((n + 1 : ℕ) : ZMod p)) *
              ((-1 : ZMod p) ^ k * (n.choose k : ZMod p) / (3 * (k : ZMod p) + 1)) := by
        intro k hk
        simp only [Finset.mem_range] at hk
        have hne : (3 * (k : ZMod p) + 1) ≠ 0 := h1 k (by omega)
        -- Key binomial identity: (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k
        have hbin : ((n + 1 : ZMod p) - (k : ZMod p)) * ((n + 1).choose k : ZMod p) =
            ((n + 1 : ℕ) : ZMod p) * (n.choose k : ZMod p) := by
          by_cases hkn : k ≤ n
          · have hnat : (n + 1 - k) * (n + 1).choose k = (n + 1) * n.choose k := by
              have hpos : 0 < k ! * (n - k)! := by positivity
              apply Nat.eq_of_mul_eq_mul_right hpos
              have ha := Nat.choose_mul_factorial_mul_factorial (show k ≤ n + 1 by omega)
              have hb := Nat.choose_mul_factorial_mul_factorial hkn
              have hfac1 : (n + 1 - k)! = (n + 1 - k) * (n - k)! := by
                rw [show n + 1 - k = (n - k) + 1 by omega, Nat.factorial_succ]
              rw [hfac1] at ha
              calc
                (n + 1 - k) * (n + 1).choose k * (k ! * (n - k)!)
                  = (n + 1).choose k * k ! * ((n + 1 - k) * (n - k)!) := by ring
                _ = (n + 1)! := ha
                _ = (n + 1) * n ! := Nat.factorial_succ n
                _ = (n + 1) * (n.choose k * k ! * (n - k)!) := by rw [← hb]
                _ = (n + 1) * n.choose k * (k ! * (n - k)!) := by ring
            have hc := congr_arg (Nat.cast (R := ZMod p)) hnat
            rw [Nat.cast_mul, Nat.cast_sub (by omega : k ≤ n + 1), Nat.cast_add, Nat.cast_one] at hc
            simpa [Nat.cast_add, Nat.cast_mul] using hc
          · have hkeq : k = n + 1 := by omega
            subst hkeq
            rw [Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
            simp
        field_simp [hne]
        push_cast at hbin ⊢
        linear_combination 3 * hbin
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      have halt : ∑ k ∈ Finset.range (n + 2), (-1 : ZMod p) ^ k * ((n + 1).choose k : ZMod p) = 0 := by
        have h := add_pow (-1 : ZMod p) 1 (n + 1)
        simp only [neg_add_cancel, zero_pow (by omega : n + 1 ≠ 0), one_pow, mul_one] at h
        exact h.symm
      rw [halt, zero_add, Finset.sum_range_succ, Nat.choose_eq_zero_of_lt (by omega : n < n + 1)]
      simp
    have hprod_step :
        ∏ j ∈ Finset.Icc 1 (n + 1), ((3 * (j : ZMod p) + 1) / (3 * (j : ZMod p))) =
        ((3 * ((n + 1 : ℕ) : ZMod p) + 1) / (3 * ((n + 1 : ℕ) : ZMod p))) *
          ∏ j ∈ Finset.Icc 1 n, ((3 * (j : ZMod p) + 1) / (3 * (j : ZMod p))) := by
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp)]
    have h3n_ne : (3 * ((n + 1 : ℕ) : ZMod p)) ≠ 0 := h2 (n + 1) (by simp)
    rw [hprod_step, ← mul_assoc,
      show (∑ k ∈ Finset.range (n + 2), (-1 : ZMod p) ^ k * ((n + 1).choose k : ZMod p) /
            (3 * (k : ZMod p) + 1)) *
          ((3 * ((n + 1 : ℕ) : ZMod p) + 1) / (3 * ((n + 1 : ℕ) : ZMod p))) =
        ((3 * ((n + 1 : ℕ) : ZMod p) + 1) *
          (∑ k ∈ Finset.range (n + 2), (-1 : ZMod p) ^ k * ((n + 1).choose k : ZMod p) /
            (3 * (k : ZMod p) + 1))) / (3 * ((n + 1 : ℕ) : ZMod p)) by ring]
    rw [hstep, mul_div_cancel_left₀ _ h3n_ne]
    exact ih h1' h2'

/-- Coefficient of `X ^ n` in `X ^ a * (X ^ 3 - C c) ^ b`. -/
theorem coeff_X_pow_mul_X_cubed_sub_C_pow {R : Type*} [CommRing R]
    (a b n : ℕ) (c : R) :
    (X ^ a * (X ^ 3 - C c : Polynomial R) ^ b).coeff n =
      if a ≤ n ∧ 3 ∣ (n - a) then
        ((-c) ^ (b - (n - a) / 3) * (b.choose ((n - a) / 3) : R))
      else 0 := by
  have hexp : (X ^ 3 - C c : Polynomial R) ^ b =
      ∑ t ∈ Finset.range (b + 1), C ((-c) ^ (b - t) * (b.choose t : R)) * X ^ (3 * t) := by
    rw [sub_eq_add_neg, add_pow]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [← pow_mul, mul_comm 3 t, ← C_neg, ← C_pow, ← C_eq_natCast, mul_assoc, ← C_mul]
    ring
  rw [hexp, Finset.mul_sum, Polynomial.finsetSum_coeff]
  have hterm : ∀ t ∈ Finset.range (b + 1),
      (X ^ a * (C ((-c) ^ (b - t) * (b.choose t : R)) * X ^ (3 * t))).coeff n =
        if a + 3 * t = n then (-c) ^ (b - t) * (b.choose t : R) else 0 := by
    intro t _
    rw [show X ^ a * (C ((-c) ^ (b - t) * (b.choose t : R)) * X ^ (3 * t)) =
        C ((-c) ^ (b - t) * (b.choose t : R)) * X ^ (a + 3 * t) by rw [pow_add]; ring]
    rw [Polynomial.coeff_C_mul_X_pow]
    by_cases heq : a + 3 * t = n
    · simp [heq]
    · simp [heq, Ne.symm heq]
  rw [Finset.sum_congr rfl hterm]
  split_ifs with hcond
  · obtain ⟨hle, hdvd⟩ := hcond
    set t₀ := (n - a) / 3
    have ht₀ : a + 3 * t₀ = n := by omega
    by_cases htb : t₀ ≤ b
    · rw [Finset.sum_eq_single t₀]
      · simp [ht₀]
      · intro t _ hne
        have : a + 3 * t ≠ n := by omega
        simp [this]
      · intro hnot
        exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    · have hch0 : b.choose t₀ = 0 := Nat.choose_eq_zero_of_lt (by omega)
      rw [hch0, Nat.cast_zero, mul_zero]
      apply Finset.sum_eq_zero
      intro t ht
      simp only [Finset.mem_range] at ht
      have : a + 3 * t ≠ n := by omega
      simp [this]
  · apply Finset.sum_eq_zero
    intro t _
    have : a + 3 * t ≠ n := by
      intro heq
      apply hcond
      refine ⟨by omega, ⟨t, by omega⟩⟩
    simp [this]

/-- Derivative identity for the dual 3-isogeny term `W^(3p - 6j - 2) * (W^3 - 4)^(3j + 1)`. -/
theorem deriv_isogeny_term_mod_two (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2)
    (j : ℕ) (hj : j ≤ (p - 1) / 2) :
    Polynomial.derivative
        ((X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) * (X ^ 3 - 4) ^ (3 * j + 1)) =
      C ((3 * j + 1 : ℕ) : ZMod p) *
        X ^ (3 * p - 6 * j - 3) * (X ^ 3 - 4) ^ (3 * j) * (X ^ 3 + 8) := by
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hge : 6 * j + 3 ≤ 3 * p := by omega
  rw [Polynomial.derivative_mul, Polynomial.derivative_pow, Polynomial.derivative_pow,
    Polynomial.derivative_X, mul_one, Polynomial.derivative_sub, Polynomial.derivative_ofNat,
    Polynomial.derivative_pow, Polynomial.derivative_X, mul_one, sub_zero]
  have hpow1 : (X : Polynomial (ZMod p)) ^ (3 * p - 6 * j - 2) =
      X * X ^ (3 * p - 6 * j - 3) := by
    rw [show 3 * p - 6 * j - 2 = (3 * p - 6 * j - 3) + 1 by omega, _root_.pow_succ']
  have hpow2 : ((X : Polynomial (ZMod p)) ^ 3 - 4) ^ (3 * j + 1) =
      (X ^ 3 - 4) * (X ^ 3 - 4) ^ (3 * j) := by
    rw [_root_.pow_succ']
  have hc_sub : C ((3 * p - 6 * j - 2 : ℕ) : ZMod p) =
      -C (2 * ((3 * j + 1 : ℕ) : ZMod p)) := by
    rw [← C_neg]
    congr 1
    have hnat : (3 * p - 6 * j - 2) + 2 * (3 * j + 1) = 3 * p := by omega
    have hcast := congr_arg (Nat.cast (R := ZMod p)) hnat
    push_cast at hcast ⊢
    rw [ZMod.natCast_self, mul_zero] at hcast
    linear_combination hcast
  rw [show 3 * p - 6 * j - 2 - 1 = 3 * p - 6 * j - 3 by omega,
    show 3 * j + 1 - 1 = 3 * j by omega,
    hc_sub, hpow1, hpow2]
  have hC2 : C (2 * ((3 * j + 1 : ℕ) : ZMod p)) = 2 * C ((3 * j + 1 : ℕ) : ZMod p) := by
    rw [map_mul, map_ofNat]
  rw [hC2, Nat.cast_ofNat, map_ofNat C 3]
  ring

/-- Wilson reflection for factorials in `ZMod p`:
`((p - 1 - a)! : ZMod p) * (a! : ZMod p) = (-1) ^ (a + 1)` for `a < p`. -/
theorem factorial_mul_sub_factorial_zmod (p : ℕ) [hp : Fact p.Prime] {a : ℕ} (ha : a < p) :
    ((p - 1 - a)! : ZMod p) * (a ! : ZMod p) = (-1 : ZMod p) ^ (a + 1) := by
  have hprod : (∏ j ∈ Finset.Icc 1 a, (p - j)) * (p - 1 - a)! = (p - 1)! :=
    prod_Icc_sub_mul_factorial p a ha
  have hcast := congr_arg (Nat.cast (R := ZMod p)) hprod
  push_cast at hcast
  rw [ZMod.wilsons_lemma p] at hcast
  have hneg : ∀ j ∈ Finset.Icc 1 a, ((p - j : ℕ) : ZMod p) = -(j : ZMod p) := by
    intro j hj
    simp only [Finset.mem_Icc] at hj
    rw [Nat.cast_sub (by omega : j ≤ p), ZMod.natCast_self, zero_sub]
  rw [Finset.prod_congr rfl hneg, Finset.prod_neg] at hcast
  have hcard : (Finset.Icc 1 a).card = a := by simp
  have hfac : (∏ j ∈ Finset.Icc 1 a, (j : ZMod p)) = (a ! : ZMod p) := by
    clear hcast hneg hcard hprod ha
    induction a with
    | zero => simp
    | succ n ih =>
      rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
      rw [Finset.prod_insert (by simp), ih, Nat.factorial_succ]; push_cast; ring
  rw [hcard, hfac] at hcast
  -- (-1)^a * a! * (p - 1 - a)! = -1 => (p - 1 - a)! * a! = (-1)^(a + 1)
  calc
    ((p - 1 - a)! : ZMod p) * (a ! : ZMod p)
      = (-1 : ZMod p) ^ a * (((-1 : ZMod p) ^ a * (a ! : ZMod p)) * ((p - 1 - a)! : ZMod p)) := by
          rw [← mul_assoc, ← mul_assoc, ← pow_add, show a + a = 2 * a by omega, pow_mul]; simp; ring
    _ = (-1 : ZMod p) ^ a * (-1 : ZMod p) := by rw [hcast]
    _ = (-1 : ZMod p) ^ (a + 1) := by rw [pow_succ]

/-- Elementary factorial identity in `ZMod p` for `p = 6 * s - 1`:
`2 ^ (4 * s) * (∏_{j=1}^{3s-1} (3j+1)/(3j)) = C(4s, 2s)`. -/
theorem two_pow_mul_D_eq_choose (p : ℕ) [hp : Fact p.Prime] (hp2 : p ≠ 2) (hmod : p % 3 = 2) :
    (2 : ZMod p) ^ (4 * ((p + 1) / 6)) *
      (∏ j ∈ Finset.Icc 1 ((p - 1) / 2), ((3 * (j : ZMod p) + 1) / (3 * (j : ZMod p)))) =
      ((2 * ((p + 1) / 3)).choose ((p + 1) / 3) : ZMod p) := by
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  set s := (p + 1) / 6 with hs_def
  have hp_eq : 6 * s = p + 1 := by omega
  have hs_pos : 1 ≤ s := by omega
  have hm_eq : (p - 1) / 2 = 3 * s - 1 := by omega
  have hk1_eq : (p + 1) / 3 = 2 * s := by omega
  rw [hm_eq, hk1_eq, show 2 * (2 * s) = 4 * s by omega]
  -- Step 1: ∏_{j=1}^{3s-1} (3j+1)/(3j) = C(5s - 1, 2s) in ZMod p
  have hD_eq :
      (∏ j ∈ Finset.Icc 1 (3 * s - 1), ((3 * (j : ZMod p) + 1) / (3 * (j : ZMod p)))) =
        ((5 * s - 1).choose (2 * s) : ZMod p) := by
    have h3ne : (3 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 3 p).mp h
      have := Nat.le_of_dvd (by decide) hd; omega
    have hterm : ∀ j ∈ Finset.Icc 1 (3 * s - 1),
        (3 * (j : ZMod p) + 1) / (3 * (j : ZMod p)) =
          ((j + 2 * s : ℕ) : ZMod p) / (j : ZMod p) := by
      intro j _
      have h6s : (3 : ZMod p) * (2 * (s : ZMod p)) = 1 := by
        have := congr_arg (Nat.cast (R := ZMod p)) hp_eq
        push_cast at this
        rw [ZMod.natCast_self, zero_add] at this
        linear_combination this
      have hnum : (3 : ZMod p) * ((j + 2 * s : ℕ) : ZMod p) = 3 * (j : ZMod p) + 1 := by
        push_cast; linear_combination h6s
      rw [← hnum, mul_div_mul_left _ _ h3ne]
    rw [Finset.prod_congr rfl hterm, Finset.prod_div_distrib]
    have hnum_prod : (∏ j ∈ Finset.Icc 1 (3 * s - 1), ((j + 2 * s : ℕ) : ZMod p)) *
        ((2 * s)! : ZMod p) = ((5 * s - 1)! : ZMod p) := by
      have hnat : (∏ j ∈ Finset.Icc 1 (3 * s - 1), (j + 2 * s)) * (2 * s)! = (5 * s - 1)! := by
        have hgen : ∀ n : ℕ, (∏ j ∈ Finset.Icc 1 n, (j + 2 * s)) * (2 * s)! = (n + 2 * s)! := by
          intro n
          induction n with
          | zero => simp
          | succ n ih =>
            rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
              ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
            rw [Finset.prod_insert (by simp), mul_assoc, ih,
              show n + 1 + 2 * s = (n + 2 * s) + 1 by omega, Nat.factorial_succ]
        have := hgen (3 * s - 1)
        rwa [show 3 * s - 1 + 2 * s = 5 * s - 1 by omega] at this
      have hc := congr_arg (Nat.cast (R := ZMod p)) hnat
      simp only [Nat.cast_mul, Nat.cast_prod] at hc; exact hc
    have hden_prod : (∏ j ∈ Finset.Icc 1 (3 * s - 1), (j : ZMod p)) = ((3 * s - 1)! : ZMod p) :=
      prod_Icc_cast_eq_factorial (3 * s - 1)
    rw [hden_prod]
    have h3s_ne : ((3 * s - 1)! : ZMod p) ≠ 0 := factorial_ne_zero_zmod p (by omega)
    have h2s_ne : ((2 * s)! : ZMod p) ≠ 0 := factorial_ne_zero_zmod p (by omega)
    rw [div_eq_iff h3s_ne]
    apply mul_right_cancel₀ h2s_ne
    rw [hnum_prod]
    have hch : (5 * s - 1).choose (2 * s) * (2 * s)! * (3 * s - 1)! = (5 * s - 1)! := by
      have := Nat.choose_mul_factorial_mul_factorial (show 2 * s ≤ 5 * s - 1 by omega)
      rwa [show 5 * s - 1 - 2 * s = 3 * s - 1 by omega] at this
    have hc := congr_arg (Nat.cast (R := ZMod p)) hch
    push_cast at hc
    linear_combination -hc
  rw [hD_eq]
  -- Step 2: Prove 2^(4s) * C(5s-1, 2s) = C(4s, 2s) via even/odd split of (4s)! + Wilson twice
  have hsplit_4s : (4 * s)! = 2 ^ (2 * s) * (2 * s)! * ∏ j ∈ Finset.Icc 1 (2 * s), (2 * j - 1) := by
    have hgen : ∀ n : ℕ, (2 * n)! = 2 ^ n * n ! * ∏ j ∈ Finset.Icc 1 n, (2 * j - 1) := by
      intro n
      induction n with
      | zero => simp
      | succ n ih =>
        rw [show Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega]
        rw [Finset.prod_insert (by simp)]
        rw [show 2 * (n + 1) - 1 = 2 * n + 1 by omega,
          show 2 * (n + 1) = (2 * n + 1) + 1 by omega, Nat.factorial_succ, Nat.factorial_succ,
          ih, pow_succ, Nat.factorial_succ]
        ring
    have := hgen (2 * s)
    rwa [show 2 * (2 * s) = 4 * s by omega] at this
  have hodd_prod :
      (∏ j ∈ Finset.Icc 1 (2 * s), ((2 * j - 1 : ℕ) : ZMod p)) * ((s - 1)! : ZMod p) =
        (2 : ZMod p) ^ (2 * s) * ((3 * s - 1)! : ZMod p) := by
    have hrew : ∀ j ∈ Finset.Icc 1 (2 * s),
        ((2 * j - 1 : ℕ) : ZMod p) = -(2 : ZMod p) * ((3 * s - j : ℕ) : ZMod p) := by
      intro j hj
      simp only [Finset.mem_Icc] at hj
      have hsum : (2 * j - 1) + 2 * (3 * s - j) = p := by omega
      have hc := congr_arg (Nat.cast (R := ZMod p)) hsum
      push_cast at hc
      rw [ZMod.natCast_self] at hc
      linear_combination hc
    rw [Finset.prod_congr rfl hrew, Finset.prod_mul_distrib, Finset.prod_const]
    have hcard : (Finset.Icc 1 (2 * s)).card = 2 * s := by simp
    rw [hcard, show (-2 : ZMod p) ^ (2 * s) = (2 : ZMod p) ^ (2 * s) by
      rw [show (-2 : ZMod p) = (-1) * 2 by ring, mul_pow, pow_mul]; simp]
    rw [mul_assoc]
    congr 1
    -- ∏_{j=1}^{2s} (3s - j) * (s - 1)! = (3s - 1)!
    have hnat : (∏ j ∈ Finset.Icc 1 (2 * s), (3 * s - j)) * (s - 1)! = (3 * s - 1)! := by
      have hgen : ∀ n : ℕ, n < 3 * s →
          (∏ j ∈ Finset.Icc 1 n, (3 * s - j)) * (3 * s - 1 - n)! = (3 * s - 1)! :=
        fun n hn => prod_Icc_sub_mul_factorial (3 * s) n hn
      have := hgen (2 * s) (by omega)
      rwa [show 3 * s - 1 - 2 * s = s - 1 by omega] at this
    have hc := congr_arg (Nat.cast (R := ZMod p)) hnat
    push_cast at hc; exact hc
  -- Combine: (4s)! * (s - 1)! = 2^(4s) * (2s)! * (3s - 1)! in ZMod p
  have h4s_eq : ((4 * s)! : ZMod p) * ((s - 1)! : ZMod p) =
      (2 : ZMod p) ^ (4 * s) * ((2 * s)! : ZMod p) * ((3 * s - 1)! : ZMod p) := by
    have hc := congr_arg (Nat.cast (R := ZMod p)) hsplit_4s
    push_cast at hc
    calc
      ((4 * s)! : ZMod p) * ((s - 1)! : ZMod p)
        = (2 : ZMod p) ^ (2 * s) * ((2 * s)! : ZMod p) *
            ((∏ j ∈ Finset.Icc 1 (2 * s), ((2 * j - 1 : ℕ) : ZMod p)) * ((s - 1)! : ZMod p)) := by
            rw [hc]; ring
      _ = (2 : ZMod p) ^ (2 * s) * ((2 * s)! : ZMod p) *
            ((2 : ZMod p) ^ (2 * s) * ((3 * s - 1)! : ZMod p)) := by rw [hodd_prod]
      _ = (2 : ZMod p) ^ (4 * s) * ((2 * s)! : ZMod p) * ((3 * s - 1)! : ZMod p) := by
            rw [show 4 * s = 2 * s + 2 * s by omega, pow_add]; ring
  -- Wilson twice: (5s-1)! * (s-1)! = (-1)^s = ((3s-1)!)^2 in ZMod p!
  have hwilson1 : ((5 * s - 1)! : ZMod p) * ((s - 1)! : ZMod p) = (-1 : ZMod p) ^ s := by
    have h := factorial_mul_sub_factorial_zmod p (a := s - 1) (by omega)
    rw [show p - 1 - (s - 1) = 5 * s - 1 by omega, show s - 1 + 1 = s by omega] at h
    exact h
  have hwilson2 : ((3 * s - 1)! : ZMod p) * ((3 * s - 1)! : ZMod p) = (-1 : ZMod p) ^ s := by
    have h := factorial_mul_sub_factorial_zmod p (a := 3 * s - 1) (by omega)
    rw [show p - 1 - (3 * s - 1) = 3 * s - 1 by omega, show 3 * s - 1 + 1 = 3 * s by omega] at h
    rw [h, show 3 * s = 2 * s + s by omega, pow_add, pow_mul]; simp
  have hwilson : ((5 * s - 1)! : ZMod p) * ((s - 1)! : ZMod p) =
      ((3 * s - 1)! : ZMod p) ^ 2 := by
    rw [hwilson1, ← hwilson2, sq]
  -- Finish by multiplying both sides by (2s)!^2 * (3s - 1)! * (s - 1)!
  have h2s_ne : ((2 * s)! : ZMod p) ≠ 0 := factorial_ne_zero_zmod p (by omega)
  have h3s_ne : ((3 * s - 1)! : ZMod p) ≠ 0 := factorial_ne_zero_zmod p (by omega)
  have hs1_ne : ((s - 1)! : ZMod p) ≠ 0 := factorial_ne_zero_zmod p (by omega)
  have hch5 : ((5 * s - 1).choose (2 * s) : ZMod p) * ((2 * s)! : ZMod p) * ((3 * s - 1)! : ZMod p) =
      ((5 * s - 1)! : ZMod p) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * s ≤ 5 * s - 1 by omega)
    rw [show 5 * s - 1 - 2 * s = 3 * s - 1 by omega] at h
    have hc := congr_arg (Nat.cast (R := ZMod p)) h
    push_cast at hc; exact hc
  have hch4 : ((4 * s).choose (2 * s) : ZMod p) * ((2 * s)! : ZMod p) ^ 2 = ((4 * s)! : ZMod p) := by
    have h := Nat.choose_mul_factorial_mul_factorial (show 2 * s ≤ 4 * s by omega)
    rw [show 4 * s - 2 * s = 2 * s by omega] at h
    have hc := congr_arg (Nat.cast (R := ZMod p)) h
    push_cast at hc; linear_combination hc
  have hmul_ne : ((2 * s)! : ZMod p) ^ 2 * ((3 * s - 1)! : ZMod p) * ((s - 1)! : ZMod p) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (pow_ne_zero 2 h2s_ne) h3s_ne) hs1_ne
  apply mul_right_cancel₀ hmul_ne
  calc
    (2 : ZMod p) ^ (4 * s) * ((5 * s - 1).choose (2 * s) : ZMod p) *
        (((2 * s)! : ZMod p) ^ 2 * ((3 * s - 1)! : ZMod p) * ((s - 1)! : ZMod p))
      = (2 : ZMod p) ^ (4 * s) * ((2 * s)! : ZMod p) *
          (((5 * s - 1).choose (2 * s) : ZMod p) * ((2 * s)! : ZMod p) *
            ((3 * s - 1)! : ZMod p)) * ((s - 1)! : ZMod p) := by ring
    _ = (2 : ZMod p) ^ (4 * s) * ((2 * s)! : ZMod p) *
          (((5 * s - 1)! : ZMod p) * ((s - 1)! : ZMod p)) := by rw [hch5]; ring
    _ = (2 : ZMod p) ^ (4 * s) * ((2 * s)! : ZMod p) * ((3 * s - 1)! : ZMod p) ^ 2 := by
          rw [hwilson]
    _ = ((2 : ZMod p) ^ (4 * s) * ((2 * s)! : ZMod p) * ((3 * s - 1)! : ZMod p)) *
          ((3 * s - 1)! : ZMod p) := by ring
    _ = (((4 * s)! : ZMod p) * ((s - 1)! : ZMod p)) * ((3 * s - 1)! : ZMod p) := by
          rw [← h4s_eq]
    _ = (((4 * s).choose (2 * s) : ZMod p) * ((2 * s)! : ZMod p) ^ 2) *
          ((s - 1)! : ZMod p) * ((3 * s - 1)! : ZMod p) := by rw [← hch4]
    _ = ((4 * s).choose (2 * s) : ZMod p) *
          (((2 * s)! : ZMod p) ^ 2 * ((3 * s - 1)! : ZMod p) * ((s - 1)! : ZMod p)) := by ring

/-- Core evaluation for `p ≡ 2 (mod 3)`, `p ≠ 2`:
`∑_{k=0}^{(p-1)/2} C(2k, k) / (3k + 1) = 2 / C(2(p+1)/3, (p+1)/3)` in `ZMod p`. -/
theorem sum_centralBinom_div_three_mul_add_one_mod_two (p : ℕ) [hp : Fact p.Prime]
    (hp2 : p ≠ 2) (hmod : p % 3 = 2) :
    ∑ k ∈ Finset.range ((p - 1) / 2 + 1),
        ((2 * k).choose k : ZMod p) / (3 * k + 1 : ZMod p) =
      2 / ((2 * ((p + 1) / 3)).choose ((p + 1) / 3) : ZMod p) := by
  have hp_odd : p % 2 = 1 := hp.out.eq_two_or_odd.resolve_left hp2
  have hp5 : 5 ≤ p := by have := hp.out.two_le; omega
  set m := (p - 1) / 2 with hm_def
  set s := (p + 1) / 6 with hs_def
  have h2m : 2 * m + 1 = p := by omega
  have h6s : 6 * s = p + 1 := by omega
  have h3j_ne : ∀ j ≤ m, (3 * (j : ZMod p) + 1) ≠ 0 := by
    intro j hj h0
    have h0' : ((3 * j + 1 : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_add, Nat.cast_mul] using h0
    have hd := (ZMod.natCast_eq_zero_iff (3 * j + 1) p).mp h0'
    obtain ⟨q, hq⟩ := hd
    have hq_lt : q < 2 := by nlinarith
    have hq_pos : 0 < q := by nlinarith
    have hq1 : q = 1 := by omega
    subst hq1; omega
  have h3j0_ne : ∀ j ∈ Finset.Icc 1 m, (3 * (j : ZMod p)) ≠ 0 := by
    intro j hj h0
    simp only [Finset.mem_Icc] at hj
    have h0' : ((3 * j : ℕ) : ZMod p) = 0 := by simpa [Nat.cast_mul] using h0
    have hd := (ZMod.natCast_eq_zero_iff (3 * j) p).mp h0'
    rcases hp.out.dvd_mul.mp hd with h3 | hj'
    · have := Nat.le_of_dvd (by decide) h3; omega
    · have := Nat.le_of_dvd (by omega) hj'; omega
  -- Rewrite target sum as I_m = ∑_{k=0}^m (-4)^k C(m, k) / (3k + 1)
  set Im : ZMod p :=
    ∑ k ∈ Finset.range (m + 1), (-4 : ZMod p) ^ k * (m.choose k : ZMod p) / (3 * (k : ZMod p) + 1)
  have hrew : ∑ k ∈ Finset.range (m + 1), ((2 * k).choose k : ZMod p) / (3 * k + 1 : ZMod p) = Im := by
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    rw [centralBinom_zmod_eq p hp2 k (by omega)]
  rw [hrew]
  -- Define Dm and Beta sum Bm
  set Dm : ZMod p := ∏ j ∈ Finset.Icc 1 m, ((3 * (j : ZMod p) + 1) / (3 * (j : ZMod p)))
  set Bm : ZMod p :=
    ∑ k ∈ Finset.range (m + 1), (-1 : ZMod p) ^ k * (m.choose k : ZMod p) / (3 * (k : ZMod p) + 1)
  have hBeta : Bm * Dm = 1 := beta_sum_mul_prod_eq_one m h3j_ne h3j0_ne
  have hDm_ne : Dm ≠ 0 := fun h => by rw [h, mul_zero] at hBeta; exact zero_ne_one hBeta
  -- Define polynomials tL and tR in Polynomial (ZMod p)
  let tL : Polynomial (ZMod p) :=
    ∑ j ∈ Finset.range (m + 1),
      C ((m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) / (3 * (j : ZMod p) + 1)) *
      (X ^ (3 * p - 6 * j - 2) * (X ^ 3 - 4) ^ (3 * j + 1))
  let tR : Polynomial (ZMod p) :=
    ∑ k ∈ Finset.range (m + 1),
      C ((m.choose k : ZMod p) * (-1 : ZMod p) ^ (m - k) / (3 * (k : ZMod p) + 1)) *
      (X ^ (3 * k + 1 + 3 * p) + 8 * X ^ (3 * k + 1))
  -- Step A: derivative tL = derivative tR
  have hderiv : Polynomial.derivative tL = Polynomial.derivative tR := by
    have hdL : Polynomial.derivative tL = (X ^ 3 - 1) ^ m * (X ^ (3 * p) + 8) := by
      dsimp [tL]
      rw [map_sum]
      have hterm : ∀ j ∈ Finset.range (m + 1),
          Polynomial.derivative
            (C ((m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) / (3 * (j : ZMod p) + 1)) *
              (X ^ (3 * p - 6 * j - 2) * (X ^ 3 - 4) ^ (3 * j + 1))) =
          (X ^ 3 + 8) *
            (((X ^ 3 - 4) ^ 3) ^ j * ((27 : Polynomial (ZMod p)) * X ^ 6) ^ (m - j) *
              (m.choose j : Polynomial (ZMod p))) := by
        intro j hj
        simp only [Finset.mem_range] at hj
        have hne := h3j_ne j (by omega)
        rw [Polynomial.derivative_C_mul, deriv_isogeny_term_mod_two p hp2 j (by omega)]
        have hCcast : (C ((3 * j + 1 : ℕ) : ZMod p) : Polynomial (ZMod p)) =
            C (3 * (j : ZMod p) + 1) := by push_cast; rfl
        rw [hCcast]
        have hexp : 6 * (m - j) = 3 * p - 6 * j - 3 := by omega
        have hcancel :
            ((m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) / (3 * (j : ZMod p) + 1)) *
              (3 * (j : ZMod p) + 1) =
            (m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) :=
          div_mul_cancel₀ _ hne
        rw [mul_pow, ← pow_mul, ← pow_mul, hexp]
        calc
          C ((m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) / (3 * (j : ZMod p) + 1)) *
            (C (3 * (j : ZMod p) + 1) * X ^ (3 * p - 6 * j - 3) * (X ^ 3 - 4) ^ (3 * j) *
              (X ^ 3 + 8))
            = C (((m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) / (3 * (j : ZMod p) + 1)) *
                (3 * (j : ZMod p) + 1)) *
              (X ^ (3 * p - 6 * j - 3) * (X ^ 3 - 4) ^ (3 * j) * (X ^ 3 + 8)) := by
                rw [map_mul]; ring
          _ = C ((m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j)) *
              (X ^ (3 * p - 6 * j - 3) * (X ^ 3 - 4) ^ (3 * j) * (X ^ 3 + 8)) := by
                rw [hcancel]
          _ = (X ^ 3 + 8) *
              ((X ^ 3 - 4) ^ (3 * j) * (27 ^ (m - j) * X ^ (3 * p - 6 * j - 3)) *
                (m.choose j : Polynomial (ZMod p))) := by
                rw [C_mul, C_pow, C_eq_natCast, map_ofNat]; ring
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum, ← add_pow]
      have hpoly_id : ((X : Polynomial (ZMod p)) ^ 3 - 4) ^ 3 + 27 * X ^ 6 =
          (X ^ 3 - 1) * (X ^ 3 + 8) ^ 2 := by ring
      rw [hpoly_id, mul_pow, ← pow_mul]
      have hfrob8 : ((X : Polynomial (ZMod p)) ^ 3 + 8) ^ p = X ^ (3 * p) + 8 := by
        have h := add_pow_char ((X : Polynomial (ZMod p)) ^ 3) (8 : Polynomial (ZMod p)) p
        rw [← pow_mul] at h
        have h8p : (8 : Polynomial (ZMod p)) ^ p = 8 := by
          rw [← C_ofNat, ← C_pow, ZMod.pow_card, C_ofNat]
        rw [h8p] at h
        exact h
      calc
        ((X : Polynomial (ZMod p)) ^ 3 + 8) * (((X : Polynomial (ZMod p)) ^ 3 - 1) ^ m * (X ^ 3 + 8) ^ (2 * m))
          = ((X : Polynomial (ZMod p)) ^ 3 - 1) ^ m * (X ^ 3 + 8) ^ (2 * m + 1) := by rw [pow_succ]; ring
        _ = ((X : Polynomial (ZMod p)) ^ 3 - 1) ^ m * (X ^ (3 * p) + 8) := by rw [h2m, hfrob8]
    have hdR : Polynomial.derivative tR = (X ^ 3 - 1) ^ m * (X ^ (3 * p) + 8) := by
      dsimp [tR]
      rw [map_sum]
      have hterm : ∀ k ∈ Finset.range (m + 1),
          Polynomial.derivative
            (C ((m.choose k : ZMod p) * (-1 : ZMod p) ^ (m - k) / (3 * (k : ZMod p) + 1)) *
              (X ^ (3 * k + 1 + 3 * p) + 8 * X ^ (3 * k + 1))) =
          ((X ^ 3) ^ k * (-1 : Polynomial (ZMod p)) ^ (m - k) *
            (m.choose k : Polynomial (ZMod p))) * (X ^ (3 * p) + 8) := by
        intro k hk
        simp only [Finset.mem_range] at hk
        have hne := h3j_ne k (by omega)
        rw [Polynomial.derivative_C_mul, derivative_add, derivative_mul, derivative_ofNat, zero_mul,
          zero_add, derivative_pow, derivative_pow, derivative_X, mul_one, mul_one]
        have hc1 : ((3 * k + 1 + 3 * p : ℕ) : ZMod p) = 3 * (k : ZMod p) + 1 := by
          push_cast; simp
        have hc2 : ((3 * k + 1 : ℕ) : ZMod p) = 3 * (k : ZMod p) + 1 := by
          push_cast; rfl
        rw [hc1, hc2, show 3 * k + 1 + 3 * p - 1 = 3 * k + 3 * p by omega,
          show 3 * k + 1 - 1 = 3 * k by omega, pow_add]
        have hfac : C (3 * (k : ZMod p) + 1) * (X ^ (3 * k) * X ^ (3 * p)) +
            8 * (C (3 * (k : ZMod p) + 1) * X ^ (3 * k)) =
            C (3 * (k : ZMod p) + 1) * (X ^ (3 * k) * (X ^ (3 * p) + 8)) := by ring
        rw [hfac, ← mul_assoc, ← C_mul, div_mul_cancel₀ _ hne,
          C_mul, C_pow, C_eq_natCast, map_neg, map_one, ← pow_mul, mul_comm 3 k]
        ring
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul, ← add_pow, sub_eq_add_neg]
    rw [hdL, hdR]
  -- Step B: (tL - tR) has derivative 0 and only X^(2*p) can have nonzero coeff among multiples of p
  have hdiff_deriv : Polynomial.derivative (tL - tR) = 0 := by
    rw [derivative_sub, hderiv, sub_self]
  have hdeg_lt : (tL - tR).natDegree < 5 * p := by
    by_contra hge
    push Not at hge
    have hne : (tL - tR).coeff (tL - tR).natDegree ≠ 0 := by
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h0; rw [h0, natDegree_zero] at hge; omega
    set N := (tL - tR).natDegree
    have hcL : tL.coeff N = 0 := by
      dsimp [tL]; rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [coeff_C_mul, show (4 : Polynomial (ZMod p)) = C 4 from (map_ofNat C 4).symm,
        coeff_X_pow_mul_X_cubed_sub_C_pow]
      split_ifs with hc
      · have hbig : 3 * j + 1 < (N - (3 * p - 6 * j - 2)) / 3 := by omega
        rw [Nat.choose_eq_zero_of_lt hbig, Nat.cast_zero, mul_zero, mul_zero]
      · ring
    have hcR : tR.coeff N = 0 := by
      dsimp [tR]; rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X_pow,
        if_neg (by omega), if_neg (by omega)]
      ring
    exact hne (by rw [coeff_sub, hcL, hcR, sub_zero])
  have hc_other : ∀ n, n < 5 * p → p ∣ n → n ≠ 2 * p → (tL - tR).coeff n = 0 := by
    intro n hlt hdvd hn2p
    obtain ⟨r, rfl⟩ := hdvd
    have hr_cases : r = 0 ∨ r = 1 ∨ r = 3 ∨ r = 4 := by
      have hr5 : r < 5 := by nlinarith
      have hr2 : r ≠ 2 := fun h => hn2p (by rw [h, mul_comm])
      omega
    rw [coeff_sub]
    have hcL : tL.coeff (p * r) = 0 := by
      dsimp [tL]; rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro j hj
      simp only [Finset.mem_range] at hj
      rw [coeff_C_mul, show (4 : Polynomial (ZMod p)) = C 4 from (map_ofNat C 4).symm,
        coeff_X_pow_mul_X_cubed_sub_C_pow]
      split_ifs with hc
      · exfalso
        obtain ⟨hle, h3d⟩ := hc
        rcases hr_cases with rfl | rfl | rfl | rfl <;> omega
      · ring
    have hcR : tR.coeff (p * r) = 0 := by
      dsimp [tR]; rw [finsetSum_coeff]
      apply Finset.sum_eq_zero
      intro k hk
      simp only [Finset.mem_range] at hk
      rw [coeff_C_mul, coeff_add, coeff_X_pow, coeff_ofNat_mul, coeff_X_pow]
      have hndvd : ¬ p ∣ (3 * k + 1) := by
        intro hd
        have h0 : (3 * (k : ZMod p) + 1) = 0 := by
          have := (ZMod.natCast_eq_zero_iff (3 * k + 1) p).mpr hd
          simpa [Nat.cast_add, Nat.cast_mul] using this
        exact h3j_ne k (by omega) h0
      have hne1 : 3 * k + 1 + 3 * p ≠ p * r := by
        intro heq; apply hndvd
        have : p ∣ 3 * k + 1 + 3 * p := ⟨r, by linarith⟩
        exact (Nat.dvd_add_left (dvd_mul_of_dvd_right (dvd_refl p) 3)).mp this
      have hne2 : 3 * k + 1 ≠ p * r := fun heq => hndvd ⟨r, heq⟩
      rw [if_neg (Ne.symm hne1), if_neg (Ne.symm hne2)]; ring
    rw [hcL, hcR, sub_zero]
  set Cval : ZMod p := (tL - tR).coeff (2 * p)
  have heval_formula : ∀ x : ZMod p, (tL - tR).eval x = Cval * x ^ (2 * p) := by
    intro x
    rw [eval_eq_sum_dvd_coeffs hdiff_deriv x (5 * p) hdeg_lt]
    rw [Finset.sum_eq_single (2 * p)]
    · intro n hn hne
      simp only [Finset.mem_filter, Finset.mem_range] at hn
      rw [hc_other n hn.1 hn.2 hne, zero_mul]
    · intro hnot
      exfalso
      apply hnot
      simp only [Finset.mem_filter, Finset.mem_range]
      exact ⟨by omega, dvd_mul_left p 2⟩
  -- Step C: Evaluate at x = 1 to find Cval
  have htL_1 : tL.eval 1 = -3 * (27 : ZMod p) ^ m * Bm := by
    dsimp [tL]
    rw [eval_finsetSum]
    have hterm : ∀ j ∈ Finset.range (m + 1),
        eval 1 (C ((m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) / (3 * (j : ZMod p) + 1)) *
          (X ^ (3 * p - 6 * j - 2) * (X ^ 3 - 4) ^ (3 * j + 1))) =
        (-3 : ZMod p) * (27 : ZMod p) ^ m *
          ((-1 : ZMod p) ^ j * (m.choose j : ZMod p) / (3 * (j : ZMod p) + 1)) := by
      intro j hj
      simp only [Finset.mem_range] at hj
      simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_ofNat, one_pow, one_mul]
      have hsub : (1 - 4 : ZMod p) = -3 := by ring
      rw [hsub, pow_succ, pow_mul, show (-3 : ZMod p) ^ 3 = (-1) * 27 by ring, mul_pow]
      have h27 : (27 : ZMod p) ^ (m - j) * (27 : ZMod p) ^ j = (27 : ZMod p) ^ m := by
        rw [← pow_add, Nat.sub_add_cancel (by omega)]
      calc
        (m.choose j : ZMod p) * (27 : ZMod p) ^ (m - j) / (3 * (j : ZMod p) + 1) *
            ((-1 : ZMod p) ^ j * (27 : ZMod p) ^ j * (-3 : ZMod p))
          = (-3 : ZMod p) * ((27 : ZMod p) ^ (m - j) * (27 : ZMod p) ^ j) *
              ((-1 : ZMod p) ^ j * (m.choose j : ZMod p) / (3 * (j : ZMod p) + 1)) := by ring
        _ = (-3 : ZMod p) * (27 : ZMod p) ^ m *
              ((-1 : ZMod p) ^ j * (m.choose j : ZMod p) / (3 * (j : ZMod p) + 1)) := by rw [h27]
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have htR_1 : tR.eval 1 = 9 * (-1 : ZMod p) ^ m * Bm := by
    dsimp [tR]
    rw [eval_finsetSum]
    have hterm : ∀ k ∈ Finset.range (m + 1),
        eval 1 (C ((m.choose k : ZMod p) * (-1 : ZMod p) ^ (m - k) / (3 * (k : ZMod p) + 1)) *
          (X ^ (3 * k + 1 + 3 * p) + 8 * X ^ (3 * k + 1))) =
        9 * (-1 : ZMod p) ^ m *
          ((-1 : ZMod p) ^ k * (m.choose k : ZMod p) / (3 * (k : ZMod p) + 1)) := by
      intro k hk
      simp only [Finset.mem_range] at hk
      simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_ofNat, one_pow, mul_one]
      have hsign : (-1 : ZMod p) ^ (m - k) = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := by
        have h2k : (-1 : ZMod p) ^ (2 * k) = 1 := by rw [pow_mul]; simp
        calc
          (-1 : ZMod p) ^ (m - k) = (-1 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ (2 * k) := by
            rw [h2k, mul_one]
          _ = (-1 : ZMod p) ^ (m + k) := by rw [← pow_add, show m - k + 2 * k = m + k by omega]
          _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := pow_add _ _ _
      rw [hsign]
      ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have h27m : (27 : ZMod p) ^ m = -((-1 : ZMod p) ^ m) := by
    have h1 : (-27 : ZMod p) ^ m = -1 := by
      rw [show (-27 : ZMod p) = (-3 : ZMod p) ^ 3 by ring, ← pow_mul, mul_comm 3 m, pow_mul,
        neg_three_pow_half_mod_two p hp2 hmod]
      ring
    have h2 : (-27 : ZMod p) ^ m = (-1 : ZMod p) ^ m * (27 : ZMod p) ^ m := by
      rw [← mul_pow]; ring
    rw [h2] at h1
    calc
      (27 : ZMod p) ^ m = (-1 : ZMod p) ^ m * ((-1 : ZMod p) ^ m * (27 : ZMod p) ^ m) := by
        rw [← mul_assoc, ← pow_add, show m + m = 2 * m by omega, pow_mul]; simp
      _ = (-1 : ZMod p) ^ m * (-1) := by rw [h1]
      _ = -((-1 : ZMod p) ^ m) := by ring
  have hCval : Cval = -6 * (-1 : ZMod p) ^ m * Bm := by
    have h1 := heval_formula 1
    rw [one_pow, mul_one, eval_sub, htL_1, htR_1, h27m] at h1
    linear_combination -h1
  -- Step D: Evaluate at c = 2^(2s) (so c^3 = 4, c^p = c)
  set c : ZMod p := (2 : ZMod p) ^ (2 * s)
  have hc3 : c ^ 3 = 4 := by
    dsimp [c]
    rw [← pow_mul, show 2 * s * 3 = (p - 1) + 2 by omega, pow_add]
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by decide) hd; omega
    rw [ZMod.pow_card_sub_one_eq_one h2ne, one_mul]; norm_num
  have hcp : c ^ p = c := ZMod.pow_card c
  have hc2p : c ^ (2 * p) = c ^ 2 := by rw [pow_mul', hcp]
  have hc3p : c ^ (3 * p) = 4 := by rw [pow_mul', hcp, hc3]
  have htL_c : tL.eval c = 0 := by
    dsimp [tL]
    rw [eval_finsetSum]
    apply Finset.sum_eq_zero
    intro j _
    simp only [eval_mul, eval_C, eval_pow, eval_X, eval_sub, eval_ofNat, hc3, sub_self]
    rw [zero_pow (by omega : 3 * j + 1 ≠ 0), mul_zero, mul_zero]
  have htR_c : tR.eval c = 12 * c * (-1 : ZMod p) ^ m * Im := by
    dsimp [tR, Im]
    rw [eval_finsetSum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    simp only [Finset.mem_range] at hk
    simp only [eval_mul, eval_C, eval_add, eval_pow, eval_X, eval_ofNat]
    rw [pow_add, pow_add, pow_one, hc3p, pow_mul, hc3]
    have hsign : (-1 : ZMod p) ^ (m - k) = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := by
      have h2k : (-1 : ZMod p) ^ (2 * k) = 1 := by rw [pow_mul]; simp
      calc
        (-1 : ZMod p) ^ (m - k) = (-1 : ZMod p) ^ (m - k) * (-1 : ZMod p) ^ (2 * k) := by
          rw [h2k, mul_one]
        _ = (-1 : ZMod p) ^ (m + k) := by rw [← pow_add, show m - k + 2 * k = m + k by omega]
        _ = (-1 : ZMod p) ^ m * (-1 : ZMod p) ^ k := pow_add _ _ _
    rw [hsign, show (-4 : ZMod p) ^ k = (-1 : ZMod p) ^ k * (4 : ZMod p) ^ k by
      rw [← mul_pow]; ring]
    ring
  have hrel := heval_formula c
  rw [eval_sub, htL_c, zero_sub, htR_c, hCval, hc2p] at hrel
  -- -12 * c * (-1)^m * Im = -6 * (-1)^m * Bm * c^2
  -- Multiply by Dm (since Bm * Dm = 1) and cancel -6 * c * (-1)^m!
  have hc_ne : c ≠ 0 := by
    intro h; rw [h, zero_pow (by decide)] at hc3
    have hd := (ZMod.natCast_eq_zero_iff 4 p).mp hc3.symm
    have := Nat.le_of_dvd (by decide) hd; omega
  have h6_ne : (6 : ZMod p) ≠ 0 := by
    intro h
    have hd := (ZMod.natCast_eq_zero_iff 6 p).mp h
    rcases hp.out.dvd_mul.mp (show p ∣ 2 * 3 from hd) with h2 | h3
    · have := Nat.le_of_dvd (by decide) h2; omega
    · have := Nat.le_of_dvd (by decide) h3; omega
  have hm1_ne : (-1 : ZMod p) ^ m ≠ 0 := pow_ne_zero m (by simp)
  have hIm_Dm : Im * (c ^ 2 * Dm) = 2 := by
    have hstep1 : (6 : ZMod p) * (-1 : ZMod p) ^ m * c * (2 * Im * Dm - c) = 0 := by
      linear_combination -Dm * hrel + 6 * (-1 : ZMod p) ^ m * c ^ 2 * hBeta
    have hfact_ne : (6 : ZMod p) * (-1 : ZMod p) ^ m * c ≠ 0 :=
      mul_ne_zero (mul_ne_zero h6_ne hm1_ne) hc_ne
    have h2Im : 2 * Im * Dm = c := sub_eq_zero.mp ((mul_eq_zero.mp hstep1).resolve_left hfact_ne)
    -- Multiply by c^2: 2 * Im * c^2 * Dm = c^3 = 4 => Im * (c^2 * Dm) = 2!
    have h2ne : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd := (ZMod.natCast_eq_zero_iff 2 p).mp h
      have := Nat.le_of_dvd (by decide) hd; omega
    apply mul_left_cancel₀ h2ne
    calc
      2 * (Im * (c ^ 2 * Dm)) = (2 * Im * Dm) * c ^ 2 := by ring
      _ = c * c ^ 2 := by rw [h2Im]
      _ = c ^ 3 := by ring
      _ = 4 := hc3
      _ = 2 * 2 := by norm_num
  -- Connect c^2 * Dm to C(2*(p+1)/3, (p+1)/3) via two_pow_mul_D_eq_choose!
  have hc2_eq : c ^ 2 = (2 : ZMod p) ^ (4 * s) := by
    dsimp [c]; rw [← pow_mul, show 2 * s * 2 = 4 * s by omega]
  have hprod_ch : c ^ 2 * Dm = ((2 * ((p + 1) / 3)).choose ((p + 1) / 3) : ZMod p) := by
    rw [hc2_eq]
    exact two_pow_mul_D_eq_choose p hp2 hmod
  rw [hprod_ch] at hIm_Dm
  have hch_ne : ((2 * ((p + 1) / 3)).choose ((p + 1) / 3) : ZMod p) ≠ 0 := by
    intro h; rw [h, mul_zero] at hIm_Dm
    have hd := (ZMod.natCast_eq_zero_iff 2 p).mp hIm_Dm.symm
    have := Nat.le_of_dvd (by decide) hd; omega
  exact eq_div_of_mul_eq hch_ne hIm_Dm

/-- Main theorem for `OEIS/208425.lean` `conjecture_3` ($p \equiv 2 \pmod 3$). -/
theorem sum_trinomialTerm_sub_rat_num_mod_p_sq_eq_zero (p : ℕ) (hp : p.Prime)
    (hmod : p % 3 = 2) :
    ((∑ k ∈ Finset.range p, (trinomialTerm k : ℚ)) -
      (2 * p : ℚ) / ((2 * (p + 1) / 3).choose ((p + 1) / 3) : ℚ)).num % (p ^ 2 : ℤ) = 0 := by
  by_cases hp2 : p = 2
  · subst hp2
    have hsum : (∑ k ∈ Finset.range 2, (trinomialTerm k : ℚ)) = 2 := by
      simp [Finset.sum_range_succ, trinomialTerm]; norm_num
    rw [hsum]
    norm_num
  · have : Fact p.Prime := ⟨hp⟩
    have hp_odd : p % 2 = 1 := hp.eq_two_or_odd.resolve_left hp2
    have hp5 : 5 ≤ p := by have := hp.two_le; omega
    set S : ℕ := ∑ k ∈ Finset.range p, trinomialTerm k
    set Cnat : ℕ := (2 * (p + 1) / 3).choose ((p + 1) / 3)
    have h2p1 : 2 * (p + 1) / 3 = 2 * ((p + 1) / 3) := by omega
    -- First show p ∣ S and (S / p : ZMod p) = 2 / Cnat
    have hS_hs : S = ∑ k ∈ Finset.range ((p - 1) / 2 + 1), hockeyTerm p k :=
      sum_trinomialTerm_eq_hockeyStick p hp_odd
    have h3k_ndvd : ∀ k ∈ Finset.range ((p - 1) / 2 + 1), ¬ p ∣ (3 * k + 1) := by
      intro k hk hd
      simp only [Finset.mem_range] at hk
      obtain ⟨q, hq⟩ := hd
      have h3k_lt : 3 * k + 1 < 2 * p := by omega
      have hq_pos : 0 < q := by
        by_contra h0; have : q = 0 := by omega
        subst this; omega
      have hq_lt : q < 2 := by nlinarith
      have hq1 : q = 1 := by omega
      subst hq1; omega
    have hdiv_all : ∀ k ∈ Finset.range ((p - 1) / 2 + 1),
        hockeyTerm p k = p * (hockeyTerm p k / p) := by
      intro k hk
      have hd := (hockeyTerm_div_p_zmod p hp2 k (by
        simp only [Finset.mem_range] at hk; omega) (h3k_ndvd k hk)).1
      exact (Nat.mul_div_cancel' hd).symm
    have hp_dvd_S : p ∣ S := by
      rw [hS_hs, Finset.sum_congr rfl hdiv_all, ← Finset.mul_sum]
      exact dvd_mul_right p _
    have hS_div_p : ((S / p : ℕ) : ZMod p) = 2 / (Cnat : ZMod p) := by
      have hS_eq : S / p = ∑ k ∈ Finset.range ((p - 1) / 2 + 1), hockeyTerm p k / p := by
        apply Nat.eq_of_mul_eq_mul_left hp.pos
        rw [Nat.mul_div_cancel' hp_dvd_S, Finset.mul_sum, hS_hs]
        exact Finset.sum_congr rfl hdiv_all
      rw [hS_eq]
      push_cast
      have hterm_z : ∀ k ∈ Finset.range ((p - 1) / 2 + 1),
          ((hockeyTerm p k / p : ℕ) : ZMod p) =
            ((2 * k).choose k : ZMod p) / (3 * k + 1 : ZMod p) := by
        intro k hk
        exact (hockeyTerm_div_p_zmod p hp2 k (by
          simp only [Finset.mem_range] at hk; omega) (h3k_ndvd k hk)).2
      rw [Finset.sum_congr rfl hterm_z, sum_centralBinom_div_three_mul_add_one_mod_two p hp2 hmod]
      dsimp [Cnat]
      rw [h2p1]
    -- Show ¬ (p ∣ Cnat) and Cnat > 0
    have hCnat_ndvd : ¬ p ∣ Cnat := by
      intro hd
      dsimp [Cnat] at hd
      have hfac : Cnat * ((p + 1) / 3)! * (2 * (p + 1) / 3 - (p + 1) / 3)! =
          (2 * (p + 1) / 3)! :=
        Nat.choose_mul_factorial_mul_factorial (by omega)
      have hd2 : p ∣ (2 * (p + 1) / 3)! := by
        rw [← hfac]; exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hd _) _
      have hle := prime_dvd_factorial_le hp hd2
      omega
    have hCnat_pos : 0 < Cnat := Nat.choose_pos (by omega)
    have hCnat_ne_zmod : (Cnat : ZMod p) ≠ 0 := fun h =>
      hCnat_ndvd ((ZMod.natCast_eq_zero_iff Cnat p).mp h)
    -- Therefore p ∣ ((S / p : ℤ) * Cnat - 2), hence p^2 ∣ (S * Cnat - 2 * p)!
    have hp_dvd_diff : (p : ℤ) ∣ (((S / p : ℕ) : ℤ) * (Cnat : ℤ) - 2) := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      simp only [Int.cast_sub, Int.cast_mul, Int.cast_natCast, Int.cast_ofNat]
      rw [hS_div_p, div_mul_cancel₀ _ hCnat_ne_zmod, sub_self]
    have hp2_dvd_diff : ((p ^ 2 : ℕ) : ℤ) ∣ ((S : ℤ) * (Cnat : ℤ) - 2 * (p : ℤ)) := by
      have hS_mul : (S : ℤ) = (p : ℤ) * ((S / p : ℕ) : ℤ) := by
        exact_mod_cast (Nat.mul_div_cancel' hp_dvd_S).symm
      rw [hS_mul, show (p : ℤ) * ((S / p : ℕ) : ℤ) * (Cnat : ℤ) - 2 * (p : ℤ) =
          (p : ℤ) * (((S / p : ℕ) : ℤ) * (Cnat : ℤ) - 2) by ring]
      push_cast
      rw [sq]
      exact mul_dvd_mul_left (p : ℤ) hp_dvd_diff
    -- Relate to q.num where q = (S : ℚ) - (2 * p : ℚ) / (Cnat : ℚ)
    set q : ℚ := (∑ k ∈ Finset.range p, (trinomialTerm k : ℚ)) - (2 * p : ℚ) / (Cnat : ℚ)
    have hq_eq : q = (((S : ℤ) * (Cnat : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) / (Cnat : ℚ) := by
      have hsum_cast : (∑ k ∈ Finset.range p, (trinomialTerm k : ℚ)) = (S : ℚ) := by
        dsimp [S]; push_cast; rfl
      have hC_ne_q : (Cnat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      dsimp [q]
      rw [hsum_cast]
      push_cast
      field_simp [hC_ne_q]
    have hnum_eq : q.num * (Cnat : ℤ) = ((S : ℤ) * (Cnat : ℤ) - 2 * (p : ℤ)) * (q.den : ℤ) := by
      have hq1 : (q.num : ℚ) / (q.den : ℚ) =
          (((S : ℤ) * (Cnat : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) / (Cnat : ℚ) := by
        rw [Rat.num_div_den, hq_eq]
      have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
      have hC_ne_q : (Cnat : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hcross : (q.num : ℚ) * (Cnat : ℚ) =
          (((S : ℤ) * (Cnat : ℤ) - 2 * (p : ℤ) : ℤ) : ℚ) * (q.den : ℚ) := by
        field_simp [hden_ne, hC_ne_q] at hq1
        linarith [hq1]
      exact_mod_cast hcross
    have hp2_dvd_numC : ((p ^ 2 : ℕ) : ℤ) ∣ q.num * (Cnat : ℤ) := by
      rw [hnum_eq]
      exact dvd_mul_of_dvd_left hp2_dvd_diff _
    have hcop : IsCoprime ((p ^ 2 : ℕ) : ℤ) (Cnat : ℤ) := by
      have hncop : Nat.Coprime (p ^ 2) Cnat :=
        (hp.coprime_iff_not_dvd.mpr hCnat_ndvd).pow_left 2
      exact_mod_cast hncop.isCoprime
    have hp2_dvd_num : (p ^ 2 : ℤ) ∣ q.num := by
      have := hcop.dvd_of_dvd_mul_right hp2_dvd_numC
      simpa using this
    exact Int.emod_eq_zero_of_dvd hp2_dvd_num

end CentralBinomialSumMod
