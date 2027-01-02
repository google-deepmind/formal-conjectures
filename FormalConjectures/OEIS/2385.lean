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
public import FormalConjectures.Wikipedia.PalindromicPrime

/-!
# Palindromic primes

The sequence lists primes whose decimal digits read the same in both directions.

*References:*
- [A002385](https://oeis.org/A002385)
-/

@[expose] public section

namespace OeisA2385

/-- A prime with a palindromic decimal expansion. -/
def A (p : ℕ) : Prop := PalindromicPrime.IsPalindromicPrime p

instance (p : ℕ) : Decidable (A p) := inferInstanceAs
  (Decidable (p.Prime ∧ PalindromicPrime.reverse10 p = p))

@[category test, AMS 11]
theorem a_2 : A 2 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : A 3 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : A 5 := by decide +kernel

@[category test, AMS 11]
theorem a_7 : A 7 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : A 11 := by decide +kernel

@[category test, AMS 11]
theorem a_0 : ¬ A 0 := by decide +kernel

@[category test, AMS 11]
theorem a_1 : ¬ A 1 := by decide +kernel

@[category test, AMS 11]
theorem a_17 : ¬ A 17 := by decide +kernel

@[category test, AMS 11]
theorem a_121 : ¬ A 121 := by decide +kernel

/-- The primes $3,5,11$ have one-based prime indices $2,3,5$, respectively. -/
@[category test, AMS 11]
theorem qualifying_indices :
    Nat.primeCounting 3 = 2 ∧ Nat.primeCounting 5 = 3 ∧ Nat.primeCounting 11 = 5 := by
  decide +kernel

/-- The palindromic primes $2,7$ have nonprime indices. -/
@[category test, AMS 11]
theorem excluded_indices : ¬ A (Nat.primeCounting 2) ∧ ¬ A (Nat.primeCounting 7) := by
  decide +kernel

/-- The seventh prime is not palindromic. -/
@[category test, AMS 11]
theorem excluded_prime : A (Nat.primeCounting 17) ∧ ¬ A 17 := by
  decide +kernel

/--
"Conjecture: The only primes with palindromic prime indices that are palindromic primes
themselves are 3, 5 and 11."
- Ivan N. Ianakiev, Oct 10 2014

For a prime $p$, the count of all primes at most $p$ gives its one-based index.
-/
@[category research open, AMS 11]
theorem palindromic_primes_with_palindromic_prime_indices (p : ℕ) :
    A p ∧ A (Nat.primeCounting p) ↔ p = 3 ∨ p = 5 ∨ p = 11 := by
  sorry

end OeisA2385
