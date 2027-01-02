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

public import FormalConjecturesUtil

/-!
# Infinitely many unique primes (base 10)

A prime $p \notin \{2, 5\}$ is called a *unique prime* (in base $10$) if there is no other prime
$q \notin \{2, 5\}$ such that the multiplicative order of $10$ modulo $q$ equals the
multiplicative order of $10$ modulo $p$. Equivalently, $p$ is the unique prime whose decimal
reciprocal expansion $1/p$ has that period length.

Unique primes were introduced by Samuel Yates in 1980. The smallest unique primes in base $10$
are $3, 11, 37, 101, 9091, 9901, 333667, 909091, \dots$ (OEIS A040017). It is an open problem
whether there are infinitely many unique primes in base $10$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Unique_prime)
- [OEIS A040017](https://oeis.org/A040017)
- S. Yates, "Periods of unique primes," *Mathematics Magazine* 53(5), 314 (1980).
- C. Caldwell and H. Dubner, "Unique period primes," *J. Recreational Math.* 29(1), 43–48 (1998).
-/

@[expose] public section

namespace UniquePrime

/-- A prime $p \notin \{2, 5\}$ is a *unique prime* (in base $10$) if there is no other prime
$q \notin \{2, 5\}$ such that the multiplicative order of $10$ modulo $q$ equals the
multiplicative order of $10$ modulo $p$. -/
def IsUniquePrime (p : ℕ) : Prop :=
  p.Prime ∧ p ≠ 2 ∧ p ≠ 5 ∧
    ∀ q : ℕ, q.Prime → q ≠ 2 → q ≠ 5 →
      orderOf (10 : ZMod q) = orderOf (10 : ZMod p) → q = p

/-- Sanity check: $3$ is the only prime (not in $\{2, 5\}$) with period $1$. -/
@[category test, AMS 11]
theorem isUniquePrime_3 : IsUniquePrime 3 := by
  have pow_ten_eq_one_iff_dvd : ∀ {q n : ℕ}, (10 : ZMod q) ^ n = 1 ↔ q ∣ 10 ^ n - 1 := by
    intro q n
    rw [← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 10))),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
  have orderOf_ten_mod_3 : orderOf (10 : ZMod 3) = 1 :=
    Nat.dvd_one.mp (orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr (by norm_num)))
  refine ⟨by norm_num, by norm_num, by norm_num, fun q hq _ _ hord => ?_⟩
  rw [orderOf_ten_mod_3] at hord
  have hpow : (10 : ZMod q) ^ 1 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (10 : ZMod q)
  have hdvd : q ∣ 3 ^ 2 := by
    have h := pow_ten_eq_one_iff_dvd.mp hpow
    have h9 : 10 ^ 1 - 1 = 3 ^ 2 := by norm_num
    rwa [h9] at h
  exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hdvd)

/-- Sanity check: $11$ is the only prime (not in $\{2, 5\}$) with period $2$. -/
@[category test, AMS 11]
theorem isUniquePrime_11 : IsUniquePrime 11 := by
  have pow_ten_eq_one_iff_dvd : ∀ {q n : ℕ}, (10 : ZMod q) ^ n = 1 ↔ q ∣ 10 ^ n - 1 := by
    intro q n
    rw [← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 10))),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
  have orderOf_ten_eq : ∀ {q n : ℕ}, 0 < n → q ∣ 10 ^ n - 1 →
      (∀ m, 0 < m → m < n → ¬ q ∣ 10 ^ m - 1) → orderOf (10 : ZMod q) = n := by
    intro q n hn hdvd hlt
    have hord_dvd : orderOf (10 : ZMod q) ∣ n :=
      orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr hdvd)
    have hpos : 0 < orderOf (10 : ZMod q) := Nat.pos_of_dvd_of_pos hord_dvd hn
    have hle : orderOf (10 : ZMod q) ≤ n := Nat.le_of_dvd hn hord_dvd
    by_contra hne
    exact hlt (orderOf (10 : ZMod q)) hpos (lt_of_le_of_ne hle hne)
      (pow_ten_eq_one_iff_dvd.mp (pow_orderOf_eq_one (10 : ZMod q)))
  have orderOf_ten_mod_3 : orderOf (10 : ZMod 3) = 1 :=
    Nat.dvd_one.mp (orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr (by norm_num)))
  have orderOf_ten_mod_11 : orderOf (10 : ZMod 11) = 2 :=
    orderOf_ten_eq (by decide) (by norm_num) (fun m hm0 hm2 => by interval_cases m; norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, fun q hq _ _ hord => ?_⟩
  rw [orderOf_ten_mod_11] at hord
  have hpow : (10 : ZMod q) ^ 2 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (10 : ZMod q)
  have hdvd : q ∣ 3 ^ 2 * 11 := by
    have h := pow_ten_eq_one_iff_dvd.mp hpow
    have h99 : 10 ^ 2 - 1 = 3 ^ 2 * 11 := by norm_num
    rwa [h99] at h
  rcases hq.dvd_mul.mp hdvd with hq3 | hq11
  · have hqeq : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq3)
    subst hqeq
    rw [orderOf_ten_mod_3] at hord
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq11

/-- Sanity check: $37$ is the only prime (not in $\{2, 5\}$) with period $3$. -/
@[category test, AMS 11]
theorem isUniquePrime_37 : IsUniquePrime 37 := by
  have pow_ten_eq_one_iff_dvd : ∀ {q n : ℕ}, (10 : ZMod q) ^ n = 1 ↔ q ∣ 10 ^ n - 1 := by
    intro q n
    rw [← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 10))),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
  have orderOf_ten_eq : ∀ {q n : ℕ}, 0 < n → q ∣ 10 ^ n - 1 →
      (∀ m, 0 < m → m < n → ¬ q ∣ 10 ^ m - 1) → orderOf (10 : ZMod q) = n := by
    intro q n hn hdvd hlt
    have hord_dvd : orderOf (10 : ZMod q) ∣ n :=
      orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr hdvd)
    have hpos : 0 < orderOf (10 : ZMod q) := Nat.pos_of_dvd_of_pos hord_dvd hn
    have hle : orderOf (10 : ZMod q) ≤ n := Nat.le_of_dvd hn hord_dvd
    by_contra hne
    exact hlt (orderOf (10 : ZMod q)) hpos (lt_of_le_of_ne hle hne)
      (pow_ten_eq_one_iff_dvd.mp (pow_orderOf_eq_one (10 : ZMod q)))
  have orderOf_ten_mod_3 : orderOf (10 : ZMod 3) = 1 :=
    Nat.dvd_one.mp (orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr (by norm_num)))
  have orderOf_ten_mod_37 : orderOf (10 : ZMod 37) = 3 :=
    orderOf_ten_eq (by decide) (by norm_num) (fun m hm0 hm3 => by interval_cases m <;> norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, fun q hq _ _ hord => ?_⟩
  rw [orderOf_ten_mod_37] at hord
  have hpow : (10 : ZMod q) ^ 3 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (10 : ZMod q)
  have hdvd : q ∣ 3 ^ 3 * 37 := by
    have h := pow_ten_eq_one_iff_dvd.mp hpow
    have h999 : 10 ^ 3 - 1 = 3 ^ 3 * 37 := by norm_num
    rwa [h999] at h
  rcases hq.dvd_mul.mp hdvd with hq3 | hq37
  · have hqeq : q = 3 :=
      (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq3)
    subst hqeq
    rw [orderOf_ten_mod_3] at hord
    omega
  · exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq37

/-- Sanity check: $101$ is the only prime (not in $\{2, 5\}$) with period $4$. -/
@[category test, AMS 11]
theorem isUniquePrime_101 : IsUniquePrime 101 := by
  have pow_ten_eq_one_iff_dvd : ∀ {q n : ℕ}, (10 : ZMod q) ^ n = 1 ↔ q ∣ 10 ^ n - 1 := by
    intro q n
    rw [← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 10))),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
  have orderOf_ten_eq : ∀ {q n : ℕ}, 0 < n → q ∣ 10 ^ n - 1 →
      (∀ m, 0 < m → m < n → ¬ q ∣ 10 ^ m - 1) → orderOf (10 : ZMod q) = n := by
    intro q n hn hdvd hlt
    have hord_dvd : orderOf (10 : ZMod q) ∣ n :=
      orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr hdvd)
    have hpos : 0 < orderOf (10 : ZMod q) := Nat.pos_of_dvd_of_pos hord_dvd hn
    have hle : orderOf (10 : ZMod q) ≤ n := Nat.le_of_dvd hn hord_dvd
    by_contra hne
    exact hlt (orderOf (10 : ZMod q)) hpos (lt_of_le_of_ne hle hne)
      (pow_ten_eq_one_iff_dvd.mp (pow_orderOf_eq_one (10 : ZMod q)))
  have orderOf_ten_mod_3 : orderOf (10 : ZMod 3) = 1 :=
    Nat.dvd_one.mp (orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr (by norm_num)))
  have orderOf_ten_mod_11 : orderOf (10 : ZMod 11) = 2 :=
    orderOf_ten_eq (by decide) (by norm_num) (fun m hm0 hm2 => by interval_cases m; norm_num)
  have orderOf_ten_mod_101 : orderOf (10 : ZMod 101) = 4 :=
    orderOf_ten_eq (by decide) (by norm_num) (fun m hm0 hm4 => by interval_cases m <;> norm_num)
  refine ⟨by norm_num, by norm_num, by norm_num, fun q hq _ _ hord => ?_⟩
  rw [orderOf_ten_mod_101] at hord
  have hpow : (10 : ZMod q) ^ 4 = 1 := by
    rw [← hord]
    exact pow_orderOf_eq_one (10 : ZMod q)
  have hdvd : q ∣ 3 ^ 2 * 11 * 101 := by
    have h := pow_ten_eq_one_iff_dvd.mp hpow
    have h9999 : 10 ^ 4 - 1 = 3 ^ 2 * 11 * 101 := by norm_num
    rwa [h9999] at h
  rcases hq.dvd_mul.mp hdvd with hq99 | hq101
  · rcases hq.dvd_mul.mp hq99 with hq3 | hq11
    · have hqeq : q = 3 :=
        (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hq3)
      subst hqeq
      rw [orderOf_ten_mod_3] at hord
      omega
    · have hqeq : q = 11 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq11
      subst hqeq
      rw [orderOf_ten_mod_11] at hord
      omega
  · exact (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hq101

/-- Sanity check: $7$ is not a unique prime because $13$ also has period $6$. -/
@[category test, AMS 11]
theorem not_isUniquePrime_7 : ¬ IsUniquePrime 7 := by
  have pow_ten_eq_one_iff_dvd : ∀ {q n : ℕ}, (10 : ZMod q) ^ n = 1 ↔ q ∣ 10 ^ n - 1 := by
    intro q n
    rw [← ZMod.natCast_eq_zero_iff,
      Nat.cast_sub (Nat.succ_le_of_lt (Nat.pow_pos (by decide : 0 < 10))),
      Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, sub_eq_zero]
  have orderOf_ten_eq : ∀ {q n : ℕ}, 0 < n → q ∣ 10 ^ n - 1 →
      (∀ m, 0 < m → m < n → ¬ q ∣ 10 ^ m - 1) → orderOf (10 : ZMod q) = n := by
    intro q n hn hdvd hlt
    have hord_dvd : orderOf (10 : ZMod q) ∣ n :=
      orderOf_dvd_of_pow_eq_one (pow_ten_eq_one_iff_dvd.mpr hdvd)
    have hpos : 0 < orderOf (10 : ZMod q) := Nat.pos_of_dvd_of_pos hord_dvd hn
    have hle : orderOf (10 : ZMod q) ≤ n := Nat.le_of_dvd hn hord_dvd
    by_contra hne
    exact hlt (orderOf (10 : ZMod q)) hpos (lt_of_le_of_ne hle hne)
      (pow_ten_eq_one_iff_dvd.mp (pow_orderOf_eq_one (10 : ZMod q)))
  have orderOf_ten_mod_7 : orderOf (10 : ZMod 7) = 6 :=
    orderOf_ten_eq (by decide) (by norm_num) (fun m hm0 hm6 => by interval_cases m <;> norm_num)
  have orderOf_ten_mod_13 : orderOf (10 : ZMod 13) = 6 :=
    orderOf_ten_eq (by decide) (by norm_num) (fun m hm0 hm6 => by interval_cases m <;> norm_num)
  intro ⟨_, _, _, huniq⟩
  have h13 : 13 = 7 := huniq 13 (by norm_num) (by norm_num) (by norm_num) (by
    rw [orderOf_ten_mod_13, orderOf_ten_mod_7])
  omega

/--
Are there infinitely many unique primes in base $10$?
This question is posed by C. Caldwell and H. Dubner, "Unique period primes,"
*J. Recreational Math.* 29(1), 43–48 (1998).
See [OEIS A040017](https://oeis.org/A040017) for examples.
-/
@[category research open, question, AMS 11]
theorem infinitely_many_unique_primes :
    Set.Infinite {p : ℕ | IsUniquePrime p} := by
  sorry

end UniquePrime
