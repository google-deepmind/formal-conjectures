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
# Subfactorial primes

The *subfactorial* $!n$ (also called the number of derangements of $n$ objects) counts the
permutations of $n$ elements with no fixed points. It satisfies $!0 = 1$, $!1 = 0$ and
$!(n + 2) = (n + 1) \, (!(n + 1) + {!n})$, and begins
$1, 0, 1, 2, 9, 44, 265, 1854, 14833, 133496, \dots$ (OEIS A000166).

A *subfactorial prime* is a prime number of the form $!k - 1$ or $!k + 1$ (OEIS A100015).
The known subfactorial primes are
$2 = {!0} + 1 = {!2} + 1$, $3 = {!3} + 1$, $43 = {!5} - 1$,
$481066515733 = {!15} - 1$ and $130850092279663 = {!17} - 1$, and no further ones exist for
$k \le 2000$. It is not known whether there are infinitely many subfactorial primes.

*References:*
- [OEIS A100015](https://oeis.org/A100015)
- [OEIS A000166](https://oeis.org/A000166)
- [Wikipedia, Derangement](https://en.wikipedia.org/wiki/Derangement)
-/

@[expose] public section

namespace SubfactorialPrime

/--
A *subfactorial prime* is a prime number of the form $!k - 1$ or $!k + 1$ for some natural
number $k$, where $!k$ is the subfactorial (the number of derangements of $k$ objects).
-/
def IsSubfactorialPrime (p : ℕ) : Prop :=
  p.Prime ∧ ∃ k : ℕ, numDerangements k = p + 1 ∨ p = numDerangements k + 1

/--
**Subfactorial prime problem.** Are there infinitely many subfactorial primes?
-/
@[category research open, AMS 11]
theorem infinite_subfactorial_primes : {p : ℕ | IsSubfactorialPrime p}.Infinite := by
  sorry

/--
Are there infinitely many $k$ such that $!k - 1$ or $!k + 1$ is prime?
-/
@[category research open, AMS 11]
theorem infinite_subfactorial_primes.indices :
    {k : ℕ | (numDerangements k - 1).Prime ∨ (numDerangements k + 1).Prime}.Infinite := by
  sorry

/-! ### Values of the subfactorial -/

@[category test, AMS 11]
theorem numDerangements_two : numDerangements 2 = 1 := rfl

@[category test, AMS 11]
theorem numDerangements_three : numDerangements 3 = 2 := rfl

@[category test, AMS 11]
theorem numDerangements_four : numDerangements 4 = 9 := rfl

@[category test, AMS 11]
theorem numDerangements_five : numDerangements 5 = 44 := rfl

@[category test, AMS 11]
theorem numDerangements_six : numDerangements 6 = 265 := rfl

/-! ### Basic properties -/

/-- The subfactorial is monotone from $1$ on: $!k \le !(k + 1)$ for $k \ge 1$. -/
@[category API, AMS 11]
theorem numDerangements_le_succ {k : ℕ} (hk : 1 ≤ k) :
    numDerangements k ≤ numDerangements (k + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have e : m + 1 + 1 = m + 2 := rfl
  rw [e, numDerangements_add_two]
  calc numDerangements (m + 1) = 1 * numDerangements (m + 1) := (one_mul _).symm
    _ ≤ (m + 1) * (numDerangements m + numDerangements (m + 1)) :=
      Nat.mul_le_mul (by omega) (Nat.le_add_left _ _)

/-- The subfactorial is monotone on $[1, \infty)$. -/
@[category API, AMS 11]
theorem numDerangements_le_of_le {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    numDerangements m ≤ numDerangements n := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ k hk ih => exact ih.trans (numDerangements_le_succ (by omega))

/-- $k \le {!k}$ for $k \ge 4$. -/
@[category API, AMS 11]
theorem le_numDerangements {k : ℕ} (hk : 4 ≤ k) : k ≤ numDerangements k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    match k, hk with
    | 4, _ => decide
    | 5, _ => decide
    | m + 6, _ =>
      have h1 : m + 5 ≤ numDerangements (m + 5) := ih (m + 5) (by omega) (by omega)
      have e1 : m + 6 = (m + 4) + 2 := rfl
      have e2 : m + 4 + 1 = m + 5 := rfl
      rw [e1, numDerangements_add_two, e2]
      have h2 : m + 5 ≤ numDerangements (m + 4) + numDerangements (m + 5) := by omega
      have h3 : 2 * (m + 5) ≤
          (m + 5) * (numDerangements (m + 4) + numDerangements (m + 5)) :=
        Nat.mul_le_mul (by omega) h2
      omega

/-- $!k$ is positive for $k \ne 1$. -/
@[category API, AMS 11]
theorem numDerangements_pos_of_ne_one {k : ℕ} (hk : k ≠ 1) : 0 < numDerangements k := by
  rcases Nat.lt_or_ge k 4 with h | h
  · interval_cases k <;> first | omega | decide
  · have := le_numDerangements h
    omega

/-! ### Small subfactorial primes and non-examples -/

/-- ${!0} + 1 = 2$ is prime. -/
@[category test, AMS 11]
theorem prime_numDerangements_zero_add_one : (numDerangements 0 + 1).Prime := by
  rw [show numDerangements 0 + 1 = 2 from rfl]; norm_num

/-- ${!3} + 1 = 3$ is prime. -/
@[category test, AMS 11]
theorem prime_numDerangements_three_add_one : (numDerangements 3 + 1).Prime := by
  rw [show numDerangements 3 + 1 = 3 from rfl]; norm_num

/-- ${!5} - 1 = 43$ is prime. -/
@[category test, AMS 11]
theorem prime_numDerangements_five_sub_one : (numDerangements 5 - 1).Prime := by
  rw [show numDerangements 5 - 1 = 43 from rfl]; norm_num

/-- ${!4} - 1 = 8$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_numDerangements_four_sub_one : ¬ (numDerangements 4 - 1).Prime := by
  rw [show numDerangements 4 - 1 = 8 from rfl]; norm_num

/-- ${!4} + 1 = 10$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_numDerangements_four_add_one : ¬ (numDerangements 4 + 1).Prime := by
  rw [show numDerangements 4 + 1 = 10 from rfl]; norm_num

/-- ${!6} + 1 = 266$ is not prime. -/
@[category test, AMS 11]
theorem not_prime_numDerangements_six_add_one : ¬ (numDerangements 6 + 1).Prime := by
  rw [show numDerangements 6 + 1 = 266 from rfl]; norm_num

/-- $2$ is a subfactorial prime, since $2 = {!2} + 1$. -/
@[category test, AMS 11]
theorem isSubfactorialPrime_two : IsSubfactorialPrime 2 :=
  ⟨by norm_num, 2, Or.inr rfl⟩

/-- $3$ is a subfactorial prime, since $3 = {!3} + 1$. -/
@[category test, AMS 11]
theorem isSubfactorialPrime_three : IsSubfactorialPrime 3 :=
  ⟨by norm_num, 3, Or.inr rfl⟩

/-- $43$ is a subfactorial prime, since $43 = {!5} - 1$. -/
@[category test, AMS 11]
theorem isSubfactorialPrime_fortyThree : IsSubfactorialPrime 43 :=
  ⟨by norm_num, 5, Or.inl rfl⟩

/-- $5$ is not a subfactorial prime: the subfactorials are $1, 0, 1, 2, 9, 44, \dots$,
so $!k$ is never $4$ or $6$. -/
@[category test, AMS 11]
theorem not_isSubfactorialPrime_five : ¬ IsSubfactorialPrime 5 := by
  rintro ⟨-, k, hk⟩
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k <;> rcases hk with h | h <;> revert h <;> decide
  · have h1 : numDerangements 6 ≤ numDerangements k := numDerangements_le_of_le (by norm_num) h
    rw [numDerangements_six] at h1
    rcases hk with h | h <;> omega

/-- $7$ is not a subfactorial prime: the subfactorials are $1, 0, 1, 2, 9, 44, \dots$,
so $!k$ is never $6$ or $8$. -/
@[category test, AMS 11]
theorem not_isSubfactorialPrime_seven : ¬ IsSubfactorialPrime 7 := by
  rintro ⟨-, k, hk⟩
  rcases Nat.lt_or_ge k 6 with h | h
  · interval_cases k <;> rcases hk with h | h <;> revert h <;> decide
  · have h1 : numDerangements 6 ≤ numDerangements k := numDerangements_le_of_le (by norm_num) h
    rw [numDerangements_six] at h1
    rcases hk with h | h <;> omega

end SubfactorialPrime
