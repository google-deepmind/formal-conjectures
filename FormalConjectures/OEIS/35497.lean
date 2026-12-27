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
# Infinitely many happy primes

A positive integer is called a *happy number* (in base $10$) if repeatedly replacing it by the
sum of the squares of its base-$10$ digits eventually reaches $1$. A *happy prime* is a prime
number that is also happy. OEIS A035497 lists the happy primes, beginning with
$7, 13, 19, 23, 31, 79, 97, \dots$. It is an open conjecture that there are infinitely many
happy primes.

*References:*
- [A035497](https://oeis.org/A035497)
- [Wikipedia](https://en.wikipedia.org/wiki/Happy_number#Happy_primes)
- [Guidebook of Prime Numbers](https://rxiv.org/pdf/2611.0055v1.pdf#page=41), Section 2.1.27.
-/

@[expose] public section

namespace OeisA35497

/-- The sum of the squares of the base-$10$ digits of $n$. -/
def digitSquareSum (n : ℕ) : ℕ :=
  ((Nat.digits 10 n).map (fun d => d ^ 2)).sum

/-- A natural number $n$ is happy (in base $10$) if iterating `digitSquareSum` reaches $1$. -/
def IsHappy (n : ℕ) : Prop :=
  ∃ k : ℕ, digitSquareSum^[k] n = 1

@[category test, AMS 11]
theorem seven_is_happy_prime : Nat.Prime 7 ∧ IsHappy 7 := by
  exact ⟨by norm_num, ⟨5, by decide⟩⟩

@[category test, AMS 11]
theorem thirteen_is_happy_prime : Nat.Prime 13 ∧ IsHappy 13 := by
  exact ⟨by norm_num, ⟨2, by decide⟩⟩

@[category test, AMS 11]
theorem nineteen_is_happy_prime : Nat.Prime 19 ∧ IsHappy 19 := by
  exact ⟨by norm_num, ⟨4, by decide⟩⟩

@[category test, AMS 11]
theorem twenty_three_is_happy_prime : Nat.Prime 23 ∧ IsHappy 23 := by
  exact ⟨by norm_num, ⟨3, by decide⟩⟩

/--
Conjecture: There are infinitely many happy primes (base-$10$ happy numbers that are prime).
See [Guidebook of Prime Numbers, Section 2.1.27](https://rxiv.org/pdf/2611.0055v1.pdf#page=41).
-/
@[category research open, AMS 11]
theorem conjecture : Set.Infinite {p : ℕ | p.Prime ∧ IsHappy p} := by
  sorry

end OeisA35497
