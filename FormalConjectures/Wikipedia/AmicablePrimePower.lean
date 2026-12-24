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
# Can a Prime Power be a Member of an Amicable Pair?

Two distinct positive integers form an *amicable pair* if each is the sum of the proper divisors of
the other, equivalently $\sigma(a) = \sigma(b) = a + b$. All prime powers are deficient, but it is
not known whether a prime power $p^n$ can be a member of an amicable pair. If such a prime power
exists, then $p^n > 10^{1500}$ and $n > 1400$.

*References:*
- [ProofWiki: Can a Prime Power be a Member of an Amicable Pair?](https://proofwiki.org/wiki/Can_a_Prime_Power_be_a_Member_of_an_Amicable_Pair%3F)
- [Wikipedia: Prime power](https://en.wikipedia.org/wiki/Prime_power)
- [Wikipedia: Amicable numbers](https://en.wikipedia.org/wiki/Amicable_numbers)
-/

@[expose] public section

namespace AmicablePrimePower

open scoped ArithmeticFunction.sigma

/--
**Can a prime power be a member of an amicable pair?**
Is there a prime power $p^n$ that belongs to an amicable pair?
-/
@[category research open, question, AMS 11]
theorem amicable_prime_power :
    ∃ a b : ℕ, IsAmicable a b ∧ IsPrimePow a := by
  sorry

/-- The classic amicable pair $(220, 284)$. -/
@[category test, AMS 11]
theorem amicable_220_284 : IsAmicable 220 284 := by
  constructor <;> decide

/-- $220 = 2^2 \cdot 5 \cdot 11$ is not a prime power. -/
@[category test, AMS 11]
theorem not_isPrimePow_220 : ¬ IsPrimePow 220 := by
  intro h
  obtain ⟨p, k, hp, hk, hpk⟩ := (isPrimePow_nat_iff 220).mp h
  have hp' : p.Prime := hp
  have hmul : 2 * 2 * 5 * 11 = p ^ k := by norm_num; exact hpk.symm
  have hdvd : p ∣ 2 * 2 * 5 * 11 := hmul ▸ dvd_pow_self p hk.ne'
  have hcases : p = 2 ∨ p = 5 ∨ p = 11 := by
    rcases (Nat.Prime.dvd_mul hp').mp hdvd with h1 | h1
    · rcases (Nat.Prime.dvd_mul hp').mp h1 with h2 | h2
      · rcases (Nat.Prime.dvd_mul hp').mp h2 with h3 | h3
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h3)
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hp' Nat.prime_two).mp h3)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h2))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hp' (by norm_num)).mp h1))
  have hk8 : k ≤ 8 := by
    have h1 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp'.two_le k
    by_contra hc
    have h4 : (2 : ℕ) ^ 9 ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
    have h3 : p ^ k = 220 := hpk
    norm_num at h4
    omega
  rcases hcases with rfl | rfl | rfl <;> interval_cases k <;> omega

/-- $8 = 2^3$ is a prime power. -/
@[category test, AMS 11]
theorem isPrimePow_eight : IsPrimePow 8 :=
  ⟨2, 3, Nat.prime_two.prime, by norm_num, by norm_num⟩

/-- Every prime is a prime power. -/
@[category test, AMS 11]
theorem isPrimePow_of_prime {p : ℕ} (hp : p.Prime) : IsPrimePow p :=
  hp.isPrimePow

end AmicablePrimePower
