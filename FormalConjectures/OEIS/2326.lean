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
# Multiplicative order of 2 mod $2n+1$

The multiplicative order of 2 modulo $2n+1$.
In other words, the least $m > 0$ such that $2n+1$ divides $2^m - 1$.

*References:*
- [A002326](https://oeis.org/A002326)
-/

@[expose] public section

namespace OeisA2326

/-- The multiplicative order of 2 modulo $2n+1$. -/
noncomputable def a (n : ℕ) : ℕ :=
  orderOf (2 : ZMod (2 * n + 1))

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by
  dsimp [a]
  exact Subsingleton.orderOf_eq (2 : ZMod 1)

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 2 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m; decide⟩

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 4 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 3 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 6 := by
  dsimp [a]
  rw [orderOf_eq_iff (by decide)]
  exact ⟨by decide, fun m hm1 hm2 ↦ by interval_cases m <;> decide⟩

/-- Lifting the exponent computes the order at every positive power of an odd prime. -/
@[category API, AMS 11]
theorem a_prime_pow {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k) :
    a ((p ^ k - 1) / 2) =
      orderOf (2 : ZMod p) * p ^ (k - padicValNat p (2 ^ (p - 1) - 1)) := by
  have : Fact p.Prime := ⟨hp⟩
  have odd := hp.odd_of_ne_two ho
  have hc := Nat.coprime_two_left.mpr odd
  have hu : IsUnit (2 : ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr hc
  let d := orderOf (2 : ZMod p)
  have hd : d ∣ p - 1 := ZMod.orderOf_dvd_card_sub_one hu.ne_zero
  have hd0 := Nat.pos_of_dvd_of_pos hd (Nat.sub_pos_of_lt hp.one_lt)
  have hm (m n : ℕ) : orderOf (2 : ZMod m) ∣ n ↔ m ∣ 2 ^ n - 1 := by
    rw [orderOf_dvd_iff_pow_eq_one, ← Nat.modEq_iff_dvd' (Nat.one_le_pow n 2 (by decide)),
      Nat.ModEq.comm, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one, Nat.cast_ofNat]
  have hlt (t : ℕ) (ht : t ≠ 0) :
      padicValNat p (2 ^ (d * t) - 1) = padicValNat p (2 ^ d - 1) + padicValNat p t := by
    rw [pow_mul]
    simpa only [one_pow] using padicValNat.pow_sub_pow odd (Nat.one_lt_pow hd0.ne' one_lt_two)
      ((hm p d).mp dvd_rfl) (hp.coprime_iff_not_dvd.mp (hc.symm.pow_right d)) ht
  have hv : padicValNat p (2 ^ (p - 1) - 1) = padicValNat p (2 ^ d - 1) := by
    obtain ⟨t, ht⟩ := hd
    have hn : ¬ p ∣ t := fun h ↦ Nat.not_dvd_of_pos_of_lt (Nat.sub_pos_of_lt hp.one_lt)
      (Nat.sub_lt hp.pos zero_lt_one) (ht.symm ▸ h.trans (dvd_mul_left t d))
    rw [ht, hlt t (by rintro rfl; simp at hn), padicValNat.eq_zero_of_not_dvd hn, add_zero]
  have h (t : ℕ) : orderOf (2 : ZMod (p ^ k)) ∣ d * t ↔
      p ^ (k - padicValNat p (2 ^ d - 1)) ∣ t := by
    by_cases ht : t = 0
    · simp [ht]
    rw [hm, padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (Nat.one_lt_pow
      (mul_ne_zero hd0.ne' ht) one_lt_two)).ne', hlt t ht, padicValNat_dvd_iff_le ht,
      Nat.sub_le_iff_le_add']
  have hpk := Nat.odd_iff.mp (show Odd (p ^ k) from odd.pow)
  rw [a, show 2 * ((p ^ k - 1) / 2) + 1 = p ^ k by omega, hv]
  apply Nat.dvd_antisymm ((h _).mpr dvd_rfl)
  obtain ⟨t, ht⟩ := (hm p _).mpr ((dvd_pow_self p hk.ne').trans
    ((hm (p ^ k) _).mp dvd_rfl : p ^ k ∣ 2 ^ orderOf (2 : ZMod (p ^ k)) - 1))
  rw [ht]
  exact Nat.mul_dvd_mul_left d ((h t).mp (dvd_of_eq ht))

/-- The order grows by a factor of $p$ precisely when $p^{k+1}$ does not divide
$2^{p-1}-1$. -/
@[category API, AMS 11]
theorem a_prime_pow_succ_iff {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 0 < k) :
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) ↔
      ¬ p ^ (k + 1) ∣ 2 ^ (p - 1) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have hu : IsUnit (2 : ZMod p) := by
    simpa using (ZMod.isUnit_iff_coprime 2 p).mpr (Nat.coprime_two_left.mpr (hp.odd_of_ne_two ho))
  have hn := Nat.sub_pos_of_lt hp.one_lt
  have hd := Nat.pos_of_dvd_of_pos (ZMod.orderOf_dvd_card_sub_one hu.ne_zero) hn
  rw [a_prime_pow hp ho (Nat.succ_pos _), a_prime_pow hp ho hk, Nat.mul_left_comm p,
    Nat.mul_left_cancel_iff hd, ← pow_succ', Nat.pow_right_inj hp.two_le,
    padicValNat_dvd_iff_le (Nat.sub_pos_of_lt (Nat.one_lt_pow hn.ne' one_lt_two)).ne']
  omega

/-- The $k=2$ case suffices for the entire family, separately for each odd prime. -/
@[category API, AMS 11]
theorem conjecture1_iff_forall {p : ℕ} (hp : p.Prime) (ho : p ≠ 2) :
    a ((p ^ 3 - 1) / 2) = p * a ((p ^ 2 - 1) / 2) ↔
      ∀ k : ℕ, 2 ≤ k → a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  refine ⟨fun h k hk ↦ ?_, fun h ↦ h 2 le_rfl⟩
  rw [a_prime_pow_succ_iff hp ho (by omega : 0 < k)]
  exact fun hd ↦ (a_prime_pow_succ_iff hp ho (by decide : 0 < 2)).mp h
    ((pow_dvd_pow p (Nat.succ_le_succ hk)).trans hd)

/-- Both conjectures hold for every odd prime $p<10000$, with no upper bound on $k$. -/
@[category test, AMS 11]
theorem a_prime_pow_succ_of_lt_10000 {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2)
    (hb : p < 10000) (hk : 2 ≤ k) :
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  have h : ∀ i < 100, ∀ j < 100, let n := 100 * i + j
      2 ≤ n → ¬ n ^ 3 ∣ (2 : ℕ) ^ (n - 1) - 1 := by decide +kernel
  have h' := h (p / 100) (by omega) (p % 100) (by omega)
  rw [Nat.div_add_mod] at h'
  exact (conjecture1_iff_forall hp ho).mp
    ((a_prime_pow_succ_iff hp ho (by decide : 0 < 2)).mpr (h' hp.two_le)) k hk

/--
If $p$ is an odd prime then $a((p^3-1)/2) = p \cdot a((p^2-1)/2)$.
Because otherwise $a((p^3-1)/2) < p \cdot a((p^2-1)/2)$ iff $a((p^3-1)/2) = a((p-1)/2)$
for a prime $p$. Equivalently $p^3$ divides $2^{p-1}-1$, but no such prime $p$ is known.
- Thomas Ordowski, Feb 10 2014
-/
@[category research open, AMS 11]
theorem conjecture1 (p : ℕ) (hp : p.Prime) (hp_odd : p ≠ 2) :
    a ((p ^ 3 - 1) / 2) = p * a ((p ^ 2 - 1) / 2) := by
  sorry

/--
A generalization of the previous conjecture: For each $k \ge 2$, if $p$ is an odd prime
then $a((p^{k+1}-1)/2) = p \cdot a((p^k-1)/2)$.
Computer testing of this generalized conjecture shows that there is no counterexample for $k$
and $p$ both up to 1000.
- [Ahmad J. Masad](https://oeis.org/wiki/User:Ahmad_J._Masad), Oct 17 2020

For each odd prime the two conjectures are equivalent by `conjecture1_iff_forall`.
-/
@[category research open, AMS 11]
theorem conjecture2 (k : ℕ) (hk : 2 ≤ k) (p : ℕ) (hp : p.Prime) (hp_odd : p ≠ 2) :
    a ((p ^ (k + 1) - 1) / 2) = p * a ((p ^ k - 1) / 2) := by
  sorry

end OeisA2326
