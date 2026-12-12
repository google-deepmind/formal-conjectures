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
# Catalan-Mersenne numbers

Catalan-Mersenne numbers: $a(0) = 2$; for $n \ge 0$, $a(n+1) = 2^{a(n)} - 1$.

*References:*
- [A007013](https://oeis.org/A007013)
-/

@[expose] public section

namespace OeisA7013

/-- Catalan-Mersenne numbers: $a(0) = 2$, $a(n+1) = 2^{a(n)} - 1$. -/
def a (n : ℕ) : ℕ :=
  match n with
  | 0 => 2
  | n + 1 => 2 ^ a n - 1

@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 7 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 127 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 170141183460469231731687303715884105727 := by rfl

/-- Every term is at least two. -/
@[category API, AMS 11]
private theorem two_le_a (n : ℕ) : 2 ≤ a n := by
  induction n with
  | zero => decide
  | succ n hn =>
    change 2 ≤ 2 ^ a n - 1
    have h : 2 ^ 2 ≤ 2 ^ a n := Nat.pow_le_pow_right (by decide) hn
    omega

/-- Divisibility of exponents gives divisibility of Mersenne numbers. -/
@[category API, AMS 11]
private theorem mersenne_dvd_of_dvd {u v : ℕ} (h : u ∣ v) :
    2 ^ u - 1 ∣ 2 ^ v - 1 := by
  have hu : 1 ≤ 2 ^ u := Nat.one_le_pow _ _ (by decide)
  have hv : 1 ≤ 2 ^ v := Nat.one_le_pow _ _ (by decide)
  apply Int.natCast_dvd_natCast.mp
  rw [Int.ofNat_sub hu, Int.ofNat_sub hv]
  push_cast
  exact dvd_pow_sub_one_of_dvd (r := (2 : ℤ)) h

/-- An elementary identity for consecutive Mersenne exponents. -/
@[category API, AMS 11]
private theorem double_mersenne_eq (x : ℕ) (hx : 1 ≤ x) :
    2 ^ x - 1 - 1 = 2 * (2 ^ (x - 1) - 1) := by
  have he : x = x - 1 + 1 := by omega
  have hp : 0 < 2 ^ (x - 1) := Nat.pow_pos (by decide)
  have h : 2 ^ x = 2 ^ (x - 1) * 2 := by
    conv_lhs => rw [he]
    rw [pow_succ]
  omega

/-- Every positive-indexed term of the Catalan–Mersenne sequence passes the base-two Fermat test. -/
@[category API, AMS 11]
theorem fermat_two (n : ℕ) (hn : 1 ≤ n) : a n ∣ 2 ^ (a n - 1) - 1 := by
  refine Nat.le_induction (by decide) (fun n _ ih => ?_) n hn

  have hdiv : a n ∣ a (n + 1) - 1 := by
    change a n ∣ 2 ^ a n - 1 - 1
    rw [double_mersenne_eq _ (by have := two_le_a n; omega)]
    exact dvd_mul_of_dvd_right ih _
  exact mersenne_dvd_of_dvd hdiv


/-- A nonprime term forces every later term to be a base-two Fermat pseudoprime. -/
@[category API, AMS 11]
theorem fermat_pseudoprime_of_not_prime {n : ℕ} (hn : ¬ (a n).Prime) :
    ∀ m ≥ n, 1 < a m ∧ ¬ (a m).Prime ∧ a m ∣ 2 ^ (a m - 1) - 1 := by
  have hstep (k : ℕ) (hk : ¬ (a k).Prime) : ¬ (a (k + 1)).Prime := by
    obtain ⟨d, hd, hdn, hdpos⟩ := Nat.exists_dvd_of_not_prime2 (two_le_a k) hk
    have hdp : 1 < 2 ^ d - 1 := by
      have hh : 2 ^ 2 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hdlt : 2 ^ d - 1 < a (k + 1) := by
      change _ < 2 ^ a k - 1
      have hh : 2 ^ d < 2 ^ a k := Nat.pow_lt_pow_right (by decide) hdpos
      have hpos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      omega
    intro hp
    exact (hp.eq_one_or_self_of_dvd _ (mersenne_dvd_of_dvd hd)).elim (by omega) hdlt.ne
  intro m hnm
  have hm_not : ¬ (a m).Prime := Nat.le_induction hn (fun k _ hk => hstep k hk) m hnm
  exact ⟨two_le_a m, hm_not, fermat_two m (by
    have hn' : n ≠ 0 := fun he => hn (he ▸ (by decide : (a 0).Prime))
    omega)⟩

/--
Catalan-Mersenne conjecture: All terms of the Catalan-Mersenne sequence are prime.
-/
@[category research open, AMS 11]
theorem conjecture (n : ℕ) : (a n).Prime := by
  sorry

end OeisA7013
