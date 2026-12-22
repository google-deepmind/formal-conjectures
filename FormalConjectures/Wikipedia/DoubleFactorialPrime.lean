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
# Double factorial primes

The *double factorial* $n!!$ is the product of all positive integers up to $n$ that have the
same parity as $n$, with $0!! = 1!! = 1$. For example $8!! = 8 \cdot 6 \cdot 4 \cdot 2 = 384$
and $7!! = 7 \cdot 5 \cdot 3 \cdot 1 = 105$.

A *double factorial prime* is a prime number of the form $n!! - 1$ or $n!! + 1$.
* $n!! - 1$ is prime for $n = 3, 4, 6, 8, 16, 26, 64, 82, 90, 118, 194, 214, 728, \dots$
  (OEIS A007749), giving the primes $2, 7, 47, 383, \dots$ (OEIS A117141).
* $n!! + 1$ is prime for $n = 0, 1, 2, 518, 33416, 37310, 52608, 123998, 220502, \dots$
  (OEIS A080778).

As for the factorial primes, it is not known whether there are infinitely many double factorial
primes.

*References:*
- [Wolfram MathWorld, Double Factorial Prime](https://mathworld.wolfram.com/DoubleFactorialPrime.html)
- [OEIS A007749](https://oeis.org/A007749)
- [OEIS A080778](https://oeis.org/A080778)
- [OEIS A117141](https://oeis.org/A117141)
-/

@[expose] public section

namespace DoubleFactorialPrime

open scoped Nat

/--
A *double factorial prime* is a prime number of the form $n!! - 1$ or $n!! + 1$ for some
natural number $n$.
-/
def IsDoubleFactorialPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ n : ℕ, n‼ = p + 1 ∨ p = n‼ + 1

/--
**Double factorial prime problem.** Are there infinitely many double factorial primes?
-/
@[category research open, AMS 11]
theorem infinite_doubleFactorial_primes :
    {p : ℕ | IsDoubleFactorialPrime p}.Infinite := by
  sorry

/--
Are there infinitely many $n$ such that $n!! - 1$ is prime? (OEIS A007749 lists these $n$.)
-/
@[category research open, AMS 11]
theorem infinite_doubleFactorial_primes.minus_one :
    {n : ℕ | (n‼ - 1).Prime}.Infinite := by
  sorry

/--
Are there infinitely many $n$ such that $n!! + 1$ is prime? (OEIS A080778 lists these $n$.)
-/
@[category research open, AMS 11]
theorem infinite_doubleFactorial_primes.plus_one :
    {n : ℕ | (n‼ + 1).Prime}.Infinite := by
  sorry

/-! ### Values of the double factorial -/

@[category test, AMS 11]
theorem doubleFactorial_zero : (0‼ : ℕ) = 1 := rfl

@[category test, AMS 11]
theorem doubleFactorial_three : (3‼ : ℕ) = 3 := rfl

@[category test, AMS 11]
theorem doubleFactorial_four : (4‼ : ℕ) = 8 := rfl

@[category test, AMS 11]
theorem doubleFactorial_six : (6‼ : ℕ) = 48 := rfl

@[category test, AMS 11]
theorem doubleFactorial_eight : (8‼ : ℕ) = 384 := rfl

/-! ### Basic properties -/

/-- The double factorial is monotone from $1$ on: $n!! \le (n + 1)!!$ for $n \ge 1$. -/
@[category API, AMS 11]
theorem doubleFactorial_le_succ {n : ℕ} (hn : 1 ≤ n) : n‼ ≤ (n + 1)‼ := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    match n, hn with
    | 1, _ => decide
    | 2, _ => decide
    | m + 3, _ =>
      have h1 : (m + 1)‼ ≤ (m + 2)‼ := ih (m + 1) (by omega) (by omega)
      have h2 : (m + 2)‼ ≤ (m + 3)‼ := ih (m + 2) (by omega) (by omega)
      have e1 : (m + 1 + 2)‼ = (m + 1 + 2) * (m + 1)‼ := rfl
      have e2 : (m + 2 + 2)‼ = (m + 2 + 2) * (m + 2)‼ := rfl
      show (m + 3)‼ ≤ (m + 4)‼
      have e3 : m + 3 = m + 1 + 2 := rfl
      have e4 : m + 4 = m + 2 + 2 := rfl
      rw [e3, e4, e1, e2]
      calc (m + 1 + 2) * (m + 1)‼ ≤ (m + 1 + 2) * (m + 2)‼ := Nat.mul_le_mul_left _ h1
        _ ≤ (m + 2 + 2) * (m + 2)‼ := Nat.mul_le_mul_right _ (by omega)

/-- The double factorial is monotone on $[1, \infty)$. -/
@[category API, AMS 11]
theorem doubleFactorial_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) : m‼ ≤ n‼ := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (doubleFactorial_le_succ (by omega))

/-- $n \le n!!$ for $n \ge 1$. -/
@[category API, AMS 11]
theorem le_doubleFactorial {n : ℕ} (hn : 1 ≤ n) : n ≤ n‼ := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [Nat.doubleFactorial_add_one]
  exact Nat.le_mul_of_pos_right _ (Nat.doubleFactorial_pos _)

/-- For odd $n$, the double factorial $n!!$ is odd. -/
@[category API, AMS 11]
theorem odd_doubleFactorial_of_odd {n : ℕ} (hodd : Odd n) : Odd n‼ := by
  obtain ⟨k, rfl⟩ := hodd
  induction k with
  | zero => exact ⟨0, rfl⟩
  | succ j ih =>
    have e : 2 * (j + 1) + 1 = (2 * j + 1) + 2 := by ring
    rw [e, Nat.doubleFactorial_add_two]
    exact Odd.mul ⟨j + 1, by ring⟩ ih

/-- For odd $n \ge 5$, $n!!$ is odd and at least $15$, so $n!! - 1$ is an even number
greater than $2$, hence not prime. -/
@[category API, AMS 11]
theorem not_prime_doubleFactorial_sub_one_of_odd {n : ℕ} (hn : 5 ≤ n) (hodd : Odd n) :
    ¬ (n‼ - 1).Prime := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := hodd
  have hk : 2 ≤ k := by omega
  have h15 : 15 ≤ (2 * k + 1)‼ := by
    calc 15 = (5‼ : ℕ) := rfl
      _ ≤ (2 * k + 1)‼ := doubleFactorial_le_of_le (by norm_num) (by omega)
  have hodd' : Odd ((2 * k + 1)‼) := odd_doubleFactorial_of_odd ⟨k, rfl⟩
  obtain ⟨t, ht⟩ := hodd'
  intro hp
  have h2 : 2 ∣ (2 * k + 1)‼ - 1 := ⟨t, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega

/-- For odd $n \ge 3$, $n!!$ is odd and at least $3$, so $n!! + 1$ is an even number
greater than $2$, hence not prime. -/
@[category API, AMS 11]
theorem not_prime_doubleFactorial_add_one_of_odd {n : ℕ} (hn : 3 ≤ n) (hodd : Odd n) :
    ¬ (n‼ + 1).Prime := by
  obtain ⟨k, rfl⟩ : ∃ k, n = 2 * k + 1 := hodd
  have hk : 1 ≤ k := by omega
  have h3 : 3 ≤ (2 * k + 1)‼ := by
    calc 3 = (3‼ : ℕ) := rfl
      _ ≤ (2 * k + 1)‼ := doubleFactorial_le_of_le (by norm_num) (by omega)
  have hodd' : Odd ((2 * k + 1)‼) := odd_doubleFactorial_of_odd ⟨k, rfl⟩
  obtain ⟨t, ht⟩ := hodd'
  intro hp
  have h2 : 2 ∣ (2 * k + 1)‼ + 1 := ⟨t + 1, by omega⟩
  rcases hp.eq_one_or_self_of_dvd 2 h2 with h | h <;> omega

/-! ### Small double factorial primes and non-examples -/

/-- $3!! - 1 = 2$ is prime, so $3 \in$ A007749. -/
@[category test, AMS 11]
theorem prime_doubleFactorial_three_sub_one : (3‼ - 1).Prime := by
  rw [show (3‼ - 1 : ℕ) = 2 from rfl]; norm_num

/-- $4!! - 1 = 7$ is prime, so $4 \in$ A007749. -/
@[category test, AMS 11]
theorem prime_doubleFactorial_four_sub_one : (4‼ - 1).Prime := by
  rw [show (4‼ - 1 : ℕ) = 7 from rfl]; norm_num

/-- $6!! - 1 = 47$ is prime, so $6 \in$ A007749. -/
@[category test, AMS 11]
theorem prime_doubleFactorial_six_sub_one : (6‼ - 1).Prime := by
  rw [show (6‼ - 1 : ℕ) = 47 from rfl]; norm_num

/-- $8!! - 1 = 383$ is prime, so $8 \in$ A007749. -/
@[category test, AMS 11]
theorem prime_doubleFactorial_eight_sub_one : (8‼ - 1).Prime := by
  rw [show (8‼ - 1 : ℕ) = 383 from rfl]; norm_num

/-- $0!! + 1 = 2$ is prime, so $0 \in$ A080778. -/
@[category test, AMS 11]
theorem prime_doubleFactorial_zero_add_one : (0‼ + 1).Prime := by
  rw [show (0‼ + 1 : ℕ) = 2 from rfl]; norm_num

/-- $2!! + 1 = 3$ is prime, so $2 \in$ A080778. -/
@[category test, AMS 11]
theorem prime_doubleFactorial_two_add_one : (2‼ + 1).Prime := by
  rw [show (2‼ + 1 : ℕ) = 3 from rfl]; norm_num

/-- $5!! - 1 = 14$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_doubleFactorial_five_sub_one : ¬ (5‼ - 1).Prime :=
  not_prime_doubleFactorial_sub_one_of_odd (by norm_num) ⟨2, rfl⟩

/-- $5!! + 1 = 16$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_doubleFactorial_five_add_one : ¬ (5‼ + 1).Prime :=
  not_prime_doubleFactorial_add_one_of_odd (by norm_num) ⟨2, rfl⟩

/-- $2$ is a double factorial prime, since $2 = 3!! - 1$. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_two : IsDoubleFactorialPrime 2 :=
  ⟨by norm_num, 3, Or.inl rfl⟩

/-- $7$ is a double factorial prime, since $7 = 4!! - 1$. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_seven : IsDoubleFactorialPrime 7 :=
  ⟨by norm_num, 4, Or.inl rfl⟩

/-- $47$ is a double factorial prime, since $47 = 6!! - 1$. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_fortySeven : IsDoubleFactorialPrime 47 :=
  ⟨by norm_num, 6, Or.inl rfl⟩

/-- $3$ is a double factorial prime, since $3 = 2!! + 1$. -/
@[category test, AMS 11]
theorem isDoubleFactorialPrime_three : IsDoubleFactorialPrime 3 :=
  ⟨by norm_num, 2, Or.inr rfl⟩

/-- $5$ is not a double factorial prime: the values $n!!$ for $n \ge 1$ are
$1, 2, 3, 8, 15, 48, \dots$, so $n!!$ is never $4$ or $6$. -/
@[category test, AMS 11]
theorem not_isDoubleFactorialPrime_five : ¬ IsDoubleFactorialPrime 5 := by
  rintro ⟨-, n, hn⟩
  rcases Nat.eq_zero_or_pos n with rfl | hpos
  · rcases hn with h | h <;> simp at h
  rcases Nat.lt_or_ge n 6 with h | h
  · interval_cases n <;> rcases hn with h | h <;> revert h <;> decide
  · have h1 : (6‼ : ℕ) ≤ n‼ := doubleFactorial_le_of_le (by norm_num) h
    rw [show (6‼ : ℕ) = 48 from rfl] at h1
    rcases hn with h | h <;> omega

end DoubleFactorialPrime
