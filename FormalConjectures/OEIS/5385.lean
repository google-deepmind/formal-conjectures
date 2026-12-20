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
# Safe primes

A safe prime is a prime $p$ for which $(p-1)/2$ is also prime. The sequence lists these
primes in increasing order.

*References:*
- [A005385](https://oeis.org/A005385)
-/

@[expose] public section

namespace OeisA5385

/-- Both $p$ and $(p-1)/2$ are prime. -/
def A (p : ℕ) : Prop := p.Prime ∧ ((p - 1) / 2).Prime

@[category test, AMS 11]
theorem a_5 : A 5 := by norm_num [A]

@[category test, AMS 11]
theorem a_7 : A 7 := by norm_num [A]

@[category test, AMS 11]
theorem a_11 : A 11 := by norm_num [A]

@[category test, AMS 11]
theorem a_23 : A 23 := by norm_num [A]

@[category test, AMS 11]
theorem a_47 : A 47 := by norm_num [A]

@[category test, AMS 11]
theorem a_0 : ¬ A 0 := by norm_num [A]

@[category test, AMS 11]
theorem a_2 : ¬ A 2 := by norm_num [A]

@[category test, AMS 11]
theorem a_13 : ¬ A 13 := by norm_num [A]

@[category test, AMS 11]
theorem a_15 : ¬ A 15 := by norm_num [A]

/-- The interval immediately below the proposed threshold has no safe prime. -/
@[category test, AMS 11]
theorem no_safe_prime_at_23 : ¬ ∃ p, 23 < p ∧ p < 46 ∧ A p := by
  rintro ⟨p, hp, hp', h⟩
  interval_cases p <;> norm_num [A] at h

@[category test, AMS 11]
theorem safe_prime_at_24 : ∃ p, 24 < p ∧ p < 2 * 24 ∧ A p :=
  ⟨47, by decide, by decide, a_47⟩

/--
"Conjecture: there is a strengthening of the Bertrand postulate for n >= 24: the interval
(n, 2*n) contains a safe prime."
- Vladimir Shevelev, Jul 06 2015
-/
@[category research open, AMS 11]
theorem safe_prime_between : ∀ n : ℕ, 24 ≤ n → ∃ p, n < p ∧ p < 2 * n ∧ A p := by
  sorry

end OeisA5385
