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
# $a(0) = 1$, $a(n) = a(n-1)a(n-1) + 2$

*References:*
- [A102847](https://oeis.org/A102847)
-/

@[expose] public section

namespace OeisA102847

/-- The primary defining sequence `a`.
$a(0)=1$, $a(n) = a(n-1)^2 + 2$. -/
def a : ℕ → ℕ
  | 0 => 1
  | n + 1 => (a n) ^ 2 + 2

/-- Term theorems verifying the first few values of the sequence against the official OEIS b-file -/
@[category test, AMS 11]
theorem a_0 : a 0 = 1 := by rfl

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by rfl

@[category test, AMS 11]
theorem a_2 : a 2 = 11 := by rfl

@[category test, AMS 11]
theorem a_3 : a 3 = 123 := by rfl

@[category test, AMS 11]
theorem a_4 : a 4 = 15131 := by rfl

@[category test, AMS 11]
theorem a_5 : a 5 = 228947163 := by rfl

@[category test, AMS 11]
theorem a_6 : a 6 = 52416803445748571 := by rfl

@[category test, AMS 11]
theorem not_prime_a_5 : ¬ (a 5).Prime := by
  have heq : a 5 = 3 * 76315721 := by rw [a_5]
  rw [heq]
  exact Nat.not_prime_mul (by decide) (by decide)

def conjecture.answer : ℕ := sorry

/--
Prime for $a(1) = 3$, $a(2) = 11$, $a(4) = 15131$; semiprime for $a(3) = 123 = 3 * 41$,
$a(5) = 228947163 = 3 * 76315721$.
$a(6)$, added by Jonathan Vos Post, has 4 prime factors.
$a(7) = 41 * 811^2 * 106693969 * 317171188688357726699 * 8272236925540996054440172449761$.
When is the next prime in the sequence?
-/
@[category research open, question value, AMS 11]
theorem conjecture : conjecture.answer = sInf {n : ℕ | 4 < n ∧ (a n).Prime} := by
  sorry

/-- `a` is strictly increasing. -/
@[category API, AMS 11]
theorem a_strictMono : StrictMono a := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  dsimp [a]
  have h1 : 1 ≤ a n := by
    cases n with
    | zero => decide
    | succ m => dsimp [a]; omega
  nlinarith

@[category API, AMS 11]
private theorem not_prime_of_dvd_of_lt {p m : ℕ} (hp : 1 < p) (hdvd : p ∣ m) (hlt : p < m) :
    ¬ m.Prime := by
  intro hprime
  rcases hprime.eq_one_or_self_of_dvd p hdvd with h1 | heq <;> omega

@[category API, AMS 11]
private theorem a_step_mod (n m : ℕ) : a (n + 1) % m = ((a n % m) ^ 2 + 2) % m := by
  dsimp [a]
  rw [Nat.add_mod, Nat.pow_mod, ← Nat.add_mod]

/-- Every odd-indexed term `a (2 * k + 1)` is divisible by `3`. -/
@[category API, AMS 11]
theorem three_dvd_a_odd (k : ℕ) : 3 ∣ a (2 * k + 1) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction k with
  | zero => decide
  | succ k ih =>
    have h1 : a (2 * k + 2) % 3 = 2 := by
      rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, a_step_mod, ih]; rfl
    rw [show 2 * (k + 1) + 1 = (2 * k + 2) + 1 by omega, a_step_mod, h1]; rfl

/-- No odd-indexed term `a (2 * k + 1)` with `k ≥ 1` (i.e., `n ≥ 3` odd) is prime. -/
@[category research solved, AMS 11]
theorem not_prime_a_odd {k : ℕ} (hk : 1 ≤ k) : ¬ (a (2 * k + 1)).Prime := by
  refine not_prime_of_dvd_of_lt (by decide) (three_dvd_a_odd k) ?_
  have hlt : a 1 < a (2 * k + 1) := a_strictMono (by omega)
  have ha1 : a 1 = 3 := rfl
  omega

/-- Every term `a (3 * k + 6)` is divisible by `19`. -/
@[category API, AMS 11]
theorem nineteen_dvd_a_mul3 (k : ℕ) : 19 ∣ a (3 * k + 6) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction k with
  | zero =>
    have h0 : a 0 % 19 = 1 := rfl
    have h1 : a 1 % 19 = 3 := by rw [a_step_mod, h0]; rfl
    have h2 : a 2 % 19 = 11 := by rw [a_step_mod, h1]; rfl
    have h3 : a 3 % 19 = 9 := by rw [a_step_mod, h2]; rfl
    have h4 : a 4 % 19 = 7 := by rw [a_step_mod, h3]; rfl
    have h5 : a 5 % 19 = 13 := by rw [a_step_mod, h4]; rfl
    rw [show 3 * 0 + 6 = 5 + 1 by omega, a_step_mod, h5]; rfl
  | succ k ih =>
    have h1 : a (3 * k + 7) % 19 = 2 := by
      rw [show 3 * k + 7 = (3 * k + 6) + 1 by omega, a_step_mod, ih]; rfl
    have h2 : a (3 * k + 8) % 19 = 6 := by
      rw [show 3 * k + 8 = (3 * k + 7) + 1 by omega, a_step_mod, h1]; rfl
    rw [show 3 * (k + 1) + 6 = (3 * k + 8) + 1 by omega, a_step_mod, h2]; rfl

/-- No term `a (3 * k)` with `k ≥ 2` is prime (all are divisible by `19` and `> 19`). -/
@[category research solved, AMS 11]
theorem not_prime_a_mul3 {k : ℕ} (hk : 2 ≤ k) : ¬ (a (3 * k)).Prime := by
  have heq : 3 * k = 3 * (k - 2) + 6 := by omega
  rw [heq]
  refine not_prime_of_dvd_of_lt (by decide) (nineteen_dvd_a_mul3 (k - 2)) ?_
  have hlt : a 3 < a (3 * (k - 2) + 6) := a_strictMono (by omega)
  have ha3 : a 3 = 123 := rfl
  omega

/-- Every term `a (5 * k + 3)` is divisible by `41`. -/
@[category API, AMS 11]
theorem fortyOne_dvd_a_5k_add_3 (k : ℕ) : 41 ∣ a (5 * k + 3) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction k with
  | zero =>
    have h0 : a 0 % 41 = 1 := rfl
    have h1 : a 1 % 41 = 3 := by rw [a_step_mod, h0]; rfl
    have h2 : a 2 % 41 = 11 := by rw [a_step_mod, h1]; rfl
    rw [show 5 * 0 + 3 = 2 + 1 by omega, a_step_mod, h2]; rfl
  | succ k ih =>
    have h1 : a (5 * k + 4) % 41 = 2 := by
      rw [show 5 * k + 4 = (5 * k + 3) + 1 by omega, a_step_mod, ih]; rfl
    have h2 : a (5 * k + 5) % 41 = 6 := by
      rw [show 5 * k + 5 = (5 * k + 4) + 1 by omega, a_step_mod, h1]; rfl
    have h3 : a (5 * k + 6) % 41 = 38 := by
      rw [show 5 * k + 6 = (5 * k + 5) + 1 by omega, a_step_mod, h2]; rfl
    have h4 : a (5 * k + 7) % 41 = 11 := by
      rw [show 5 * k + 7 = (5 * k + 6) + 1 by omega, a_step_mod, h3]; rfl
    rw [show 5 * (k + 1) + 3 = (5 * k + 7) + 1 by omega, a_step_mod, h4]; rfl

/-- No term `a (5 * k + 3)` is prime (all are divisible by `41` and `> 41`). -/
@[category research solved, AMS 11]
theorem not_prime_a_5k_add_3 (k : ℕ) : ¬ (a (5 * k + 3)).Prime := by
  refine not_prime_of_dvd_of_lt (by decide) (fortyOne_dvd_a_5k_add_3 k) ?_
  have hle : a 3 ≤ a (5 * k + 3) := a_strictMono.monotone (by omega)
  have ha3 : a 3 = 123 := rfl
  omega

/-- Every term `a (5 * k + 6)` is divisible by `43`. -/
@[category API, AMS 11]
theorem fortyThree_dvd_a_5k_add_6 (k : ℕ) : 43 ∣ a (5 * k + 6) := by
  rw [Nat.dvd_iff_mod_eq_zero]
  induction k with
  | zero =>
    have h0 : a 0 % 43 = 1 := rfl
    have h1 : a 1 % 43 = 3 := by rw [a_step_mod, h0]; rfl
    have h2 : a 2 % 43 = 11 := by rw [a_step_mod, h1]; rfl
    have h3 : a 3 % 43 = 37 := by rw [a_step_mod, h2]; rfl
    have h4 : a 4 % 43 = 38 := by rw [a_step_mod, h3]; rfl
    have h5 : a 5 % 43 = 27 := by rw [a_step_mod, h4]; rfl
    rw [show 5 * 0 + 6 = 5 + 1 by omega, a_step_mod, h5]; rfl
  | succ k ih =>
    have h1 : a (5 * k + 7) % 43 = 2 := by
      rw [show 5 * k + 7 = (5 * k + 6) + 1 by omega, a_step_mod, ih]; rfl
    have h2 : a (5 * k + 8) % 43 = 6 := by
      rw [show 5 * k + 8 = (5 * k + 7) + 1 by omega, a_step_mod, h1]; rfl
    have h3 : a (5 * k + 9) % 43 = 38 := by
      rw [show 5 * k + 9 = (5 * k + 8) + 1 by omega, a_step_mod, h2]; rfl
    have h4 : a (5 * k + 10) % 43 = 27 := by
      rw [show 5 * k + 10 = (5 * k + 9) + 1 by omega, a_step_mod, h3]; rfl
    rw [show 5 * (k + 1) + 6 = (5 * k + 10) + 1 by omega, a_step_mod, h4]; rfl

/-- No term `a (5 * k + 6)` is prime (all are divisible by `43` and `> 43`). -/
@[category research solved, AMS 11]
theorem not_prime_a_5k_add_6 (k : ℕ) : ¬ (a (5 * k + 6)).Prime := by
  refine not_prime_of_dvd_of_lt (by decide) (fortyThree_dvd_a_5k_add_6 k) ?_
  have hlt : a 3 < a (5 * k + 6) := a_strictMono (by omega)
  have ha3 : a 3 = 123 := rfl
  omega

/--
Combined modulo-30 obstruction for OEIS A102847: for every `n ≥ 6`, if `a n` is prime then
`n % 30 ∈ {2, 4, 10, 14, 20, 22}`, ruling out 80% (24 of 30 residue classes) of all candidate
indices for the open prime search.
-/
@[category research solved, AMS 11]
theorem conjecture.variants.mod_30_filter {n : ℕ} (hn : 6 ≤ n) (hp : (a n).Prime) :
    n % 30 ∈ ({2, 4, 10, 14, 20, 22} : Finset ℕ) := by
  have hmod2 : n % 2 = 0 := by
    by_contra h
    have hodd : n = 2 * (n / 2) + 1 := by omega
    rw [hodd] at hp
    exact not_prime_a_odd (by omega) hp
  have hmod3 : n % 3 ≠ 0 := by
    intro h0
    have hmul : n = 3 * (n / 3) := by omega
    rw [hmul] at hp
    exact not_prime_a_mul3 (by omega) hp
  have hmod5_3 : n % 5 ≠ 3 := by
    intro h3
    have h5 : n = 5 * ((n - 3) / 5) + 3 := by omega
    rw [h5] at hp
    exact not_prime_a_5k_add_3 ((n - 3) / 5) hp
  have hmod5_1 : n % 5 ≠ 1 := by
    intro h1
    have h5 : n = 5 * ((n - 6) / 5) + 6 := by omega
    rw [h5] at hp
    exact not_prime_a_5k_add_6 ((n - 6) / 5) hp
  simp only [Finset.mem_insert, Finset.mem_singleton]
  omega

end OeisA102847
