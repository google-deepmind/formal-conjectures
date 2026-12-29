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
# Sum of Fermat number and Mersenne number minus 1: $2^{2^n} + 2^n - 1$

Define $F(n) = 2^{2^n} + 1$ (the $n$-th Fermat number) and $M(n) = 2^n - 1$ (the $n$-th Mersenne
number). Then $a(n) = F(n) + M(n) - 1 = 2^{2^n} + 2^n - 1$.

*References:*
- [A119563](https://oeis.org/A119563)-/

@[expose] public section

namespace OeisA119563

/-- $a(n) = 2^{2^n} + 2^n - 1$. -/
def a (n : ℕ) : ℕ := 2 ^ (2 ^ n) + 2 ^ n - 1

/-- Value of the sequence `a` at 0. -/
@[category test, AMS 11]
theorem a_0 : a 0 = 2 := by rfl

/-- Value of the sequence `a` at 1. -/
@[category test, AMS 11]
theorem a_1 : a 1 = 5 := by rfl

/-- Value of the sequence `a` at 2. -/
@[category test, AMS 11]
theorem a_2 : a 2 = 19 := by rfl

/-- Value of the sequence `a` at 3. -/
@[category test, AMS 11]
theorem a_3 : a 3 = 263 := by rfl

/-- Value of the sequence `a` at 4. -/
@[category test, AMS 11]
theorem a_4 : a 4 = 65551 := by rfl

/-- Every term at a positive multiple of $B!$ has no prime divisor at most $B$. -/
@[category API, AMS 11]
theorem minFac_factorial_mul_succ_gt (B k : ℕ) :
    B < (a (B.factorial * (k + 1))).minFac := by
  let n := B.factorial * (k + 1)
  change B < (a n).minFac
  have hn : 0 < n := Nat.mul_pos (Nat.factorial_pos _) (Nat.succ_pos _)
  have hpow : 0 < 2 ^ n := pow_pos (by decide) _
  have hlarge : 2 ≤ (2 : ℕ) ^ (2 ^ n) := by
    simpa using Nat.pow_le_pow_right (by decide : 0 < (2 : ℕ)) (show 1 ≤ 2 ^ n from hpow)
  have ha : a n + 1 = 2 ^ (2 ^ n) + 2 ^ n := by unfold a; omega
  let p := (a n).minFac
  have hp : p.Prime := Nat.minFac_prime (by omega)
  by_contra! h
  let _ : Fact p.Prime := ⟨hp⟩
  have hz : (a n : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).2 (Nat.minFac_dvd _)
  have he : (1 : ZMod p) = 2 ^ (2 ^ n) + 2 ^ n := by
    simpa [Nat.cast_add, Nat.cast_pow, hz] using congrArg (fun x : ℕ => (x : ZMod p)) ha
  have htwo : (2 : ZMod p) ≠ 0 := by
    intro heven
    rw [heven, zero_pow (Nat.ne_of_gt hpow), zero_pow (Nat.ne_of_gt hn), add_zero] at he
    exact one_ne_zero he
  have hd : p - 1 ∣ n :=
    dvd_mul_of_dvd_left (Nat.dvd_factorial (by have := hp.two_le; omega) (by omega)) _
  obtain ⟨j, hj⟩ := hd
  have hsmall : (2 : ZMod p) ^ n = 1 := by
    rw [hj, pow_mul, ZMod.pow_card_sub_one_eq_one htwo, one_pow]
  rw [hsmall, eq_comm, add_eq_right] at he
  exact (pow_ne_zero _ htwo) he


/--
The first 5 entries are primes. Are there infinitely many primes in this sequence?-/
@[category research open, question, AMS 11]
theorem conjecture : Set.Infinite {n : ℕ | (a n).Prime} := by
  sorry

end OeisA119563
