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
# Less-fortunate numbers and Carpenter's conjecture

Let $P_n = p_n\\#$ be the product of the first $n$ primes (the primorial of the $n$-th prime).
Reo Fortune conjectured that if $q$ is the smallest prime greater than $P_n + 1$, then $q - P_n$
is prime; these differences are the *Fortunate numbers*, and Fortune's conjecture is formalized in
`FormalConjectures.Wikipedia.FortuneConjecture`.

Paul Carpenter proposed a companion sequence: let $q$ be the greatest prime less than $P_n - 1$,
and call $P_n - q$ the $n$-th *less-fortunate number* (also *lesser fortunate number*). The
sequence begins $3, 7, 11, 13, 17, 29, 23, 43, \\dots$. Carpenter conjectured that every
less-fortunate number is prime.

*References:*
- [Wikipedia, Fortunate number](https://en.wikipedia.org/wiki/Fortunate_number)
- [PrimePages glossary, Fortunate number](https://t5k.org/glossary/page.php?sort=FortunateNumber)
-/

@[expose] public section

namespace LessFortunateNumber

open Nat

/-- The product $P_{n+2}$ of the first $n + 2$ primes, i.e. the primorial of the $(n+2)$-nd prime.
The shift by $2$ ensures $P_{n+2} \\ge 6$, so that there is a prime less than $P_{n+2} - 1$. -/
noncomputable def primorialShift (n : ℕ) : ℕ := primorial (Nat.nth Nat.Prime (n + 1))

/-- The greatest prime strictly less than $P_{n+2} - 1$. -/
noncomputable def prevPrimeBefore (n : ℕ) : ℕ := Nat.findGreatest Nat.Prime (primorialShift n - 2)

/-- The $n$-th *less-fortunate number* (0-indexed): $P_{n+2} - q$, where $P_{n+2}$ is the product
of the first $n + 2$ primes and $q$ is the greatest prime less than $P_{n+2} - 1$.
Thus `lessFortunateNumber 0 = 3`, `lessFortunateNumber 1 = 7`, and so on. -/
noncomputable def lessFortunateNumber (n : ℕ) : ℕ := primorialShift n - prevPrimeBefore n

/--
**Carpenter's conjecture.** Every less-fortunate number is prime.
-/
@[category research open, AMS 11]
theorem carpenter_conjecture : ∀ n, (lessFortunateNumber n).Prime := by
  sorry

/-- The product of the first two primes is $6$, and the greatest prime less than $5$ is $3$, so the
first less-fortunate number is $6 - 3 = 3$. -/
@[category test, AMS 11]
theorem lessFortunateNumber_zero : lessFortunateNumber 0 = 3 := by
  have hP : primorialShift 0 = 6 := by
    simp only [primorialShift]; rw [Nat.nth_prime_one_eq_three]; decide
  have hq : prevPrimeBefore 0 = 3 := by
    simp only [prevPrimeBefore, hP]
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ => by norm_num, ?_⟩
    intro m hm1 hm2
    interval_cases m; norm_num
  simp only [lessFortunateNumber, hP, hq]

/-- The product of the first three primes is $30$, and the greatest prime less than $29$ is $23$,
so the second less-fortunate number is $30 - 23 = 7$. -/
@[category test, AMS 11]
theorem lessFortunateNumber_one : lessFortunateNumber 1 = 7 := by
  have hP : primorialShift 1 = 30 := by
    simp only [primorialShift]; rw [Nat.nth_prime_two_eq_five]; decide
  have hq : prevPrimeBefore 1 = 23 := by
    simp only [prevPrimeBefore, hP]
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ => by norm_num, ?_⟩
    intro m hm1 hm2
    interval_cases m <;> norm_num
  simp only [lessFortunateNumber, hP, hq]

/-- The product of the first four primes is $210$, and the greatest prime less than $209$ is $199$,
so the third less-fortunate number is $210 - 199 = 11$. -/
@[category test, AMS 11]
theorem lessFortunateNumber_two : lessFortunateNumber 2 = 11 := by
  have hP : primorialShift 2 = 210 := by
    simp only [primorialShift]; rw [Nat.nth_prime_three_eq_seven]; decide
  have hq : prevPrimeBefore 2 = 199 := by
    simp only [prevPrimeBefore, hP]
    rw [Nat.findGreatest_eq_iff]
    refine ⟨by norm_num, fun _ => by norm_num, ?_⟩
    intro m hm1 hm2
    interval_cases m <;> norm_num
  simp only [lessFortunateNumber, hP, hq]

/-- The first three less-fortunate numbers $3$, $7$ and $11$ are prime, in agreement with
Carpenter's conjecture. -/
@[category test, AMS 11]
theorem prime_lessFortunateNumber_small :
    (lessFortunateNumber 0).Prime ∧ (lessFortunateNumber 1).Prime ∧
      (lessFortunateNumber 2).Prime := by
  rw [lessFortunateNumber_zero, lessFortunateNumber_one, lessFortunateNumber_two]
  norm_num

end LessFortunateNumber
