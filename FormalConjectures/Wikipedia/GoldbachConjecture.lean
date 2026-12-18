/-
Copyright 2025 The Formal Conjectures Authors.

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
# Goldbach's conjecture

*References:*
- [Landau Problems Wikipedia Page](https://en.wikipedia.org/wiki/Landau%27s_problems#Twin_prime_conjecture)
- [Goldbach's Conjecture Wikipedia Page](https://en.wikipedia.org/wiki/Goldbach%27s_conjecture)
-/

@[expose] public section

namespace GoldbachConjecture

/--
Can every even integer greater than 2 be written as the sum of two primes?
-/
@[category research open, question, AMS 11]
theorem goldbach :
    ∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q := by
  sorry

end GoldbachConjecture

namespace TernaryGoldbachConjecture

/--
Can every odd integer greater than 5 be written as the sum of three primes?
(A prime may be used more than once.)

NB. While Harald Helfgott's solution is not published in a peer-reviewed journal yet,
his results seem generally accepted.
-/
@[category research solved, AMS 11]
theorem ternaryGoldbach (n : ℕ) (hn : 5 < n) (hn_odd : Odd n) :
    ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
  sorry

/-- The binary conjecture implies the ternary one by removing the prime 3.
The least admissible odd input is 7, leaving the even number 4. -/
@[category test, AMS 11]
theorem ternaryGoldbach_of_goldbach
    (h : ∀ n : ℕ, 2 < n → Even n → ∃ p q, Prime p ∧ Prime q ∧ n = p + q)
    (n : ℕ) (hn : 5 < n) (hn_odd : Odd n) :
    ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r := by
  obtain ⟨k, hk⟩ := hn_odd
  obtain ⟨p, q, hp, hq, he⟩ := h (n - 3) (by omega) ⟨k - 1, by omega⟩
  exact ⟨p, q, 3, Nat.prime_iff.mpr hp, Nat.prime_iff.mpr hq, by decide, by omega⟩

/-- The ternary statement gives the at-most-three-primes formulation for every
odd natural number greater than one. The exceptional inputs 3 and 5 are prime. -/
@[category test, AMS 11]
theorem atMostThreePrimes_of_ternaryGoldbach
    (h : ∀ n : ℕ, 5 < n → Odd n →
      ∃ p q r, Nat.Prime p ∧ Nat.Prime q ∧ Nat.Prime r ∧ n = p + q + r)
    (n : ℕ) (hn : 1 < n) (hn_odd : Odd n) :
    ∃ s : Multiset ℕ, s.card ≤ 3 ∧ (∀ p ∈ s, Nat.Prime p) ∧ s.sum = n := by
  by_cases h5 : 5 < n
  · obtain ⟨p, q, r, hp, hq, hr, he⟩ := h n h5 hn_odd
    refine ⟨Multiset.cons p (Multiset.cons q ({r} : Multiset ℕ)), by simp, ?_, ?_⟩
    · intro x hx
      simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl
      · exact hp
      · exact hq
      · exact hr
    · simpa [add_assoc] using he.symm
  · obtain ⟨k, hk⟩ := hn_odd
    have hp : Nat.Prime n := by
      have : n = 3 ∨ n = 5 := by omega
      rcases this with rfl | rfl <;> decide
    exact ⟨{n}, by simp, by simpa using hp, by simp⟩

end TernaryGoldbachConjecture
