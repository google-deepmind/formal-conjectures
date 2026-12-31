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
# Prime values of $p_n + q - 1$ for smaller primes $q$

Let $p_n$ be the $n$th prime, with $p_1 = 2$. The sequence counts the primes of the form
$p_n + q - 1$ as $q$ ranges over the primes strictly below $p_n$.

*References:*
- [A224748](https://oeis.org/A224748)
- [A000040](https://oeis.org/A000040)
-/

@[expose] public section

namespace OeisA224748

/-- The prime values of $p + q - 1$ as $q$ ranges over primes less than $p$. -/
def primeValues (p : ℕ) : Finset ℕ :=
  ((Nat.primesBelow p).image fun q => p + q - 1).filter Nat.Prime

/-- The number of prime values at the $n$th prime, extended by $a(0) = 0$. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => (primeValues (Nat.nth Nat.Prime n)).card

@[category test, AMS 11]
theorem a_1 : a 1 = 0 := by
  change (primeValues (Nat.nth Nat.Prime 0)).card = 0
  rw [Nat.nth_prime_zero_eq_two]
  decide

@[category test, AMS 11]
theorem a_2 : a 2 = 0 := by
  change (primeValues (Nat.nth Nat.Prime 1)).card = 0
  rw [Nat.nth_prime_one_eq_three]
  decide

@[category test, AMS 11]
theorem a_3 : a 3 = 1 := by
  change (primeValues (Nat.nth Nat.Prime 2)).card = 1
  rw [Nat.nth_prime_two_eq_five]
  decide

@[category test, AMS 11]
theorem a_4 : a 4 = 1 := by
  change (primeValues (Nat.nth Nat.Prime 3)).card = 1
  rw [Nat.nth_prime_three_eq_seven]
  decide

@[category test, AMS 11]
theorem a_5 : a 5 = 2 := by
  change (primeValues (Nat.nth Nat.Prime 4)).card = 2
  rw [Nat.nth_prime_four_eq_eleven]
  decide

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := rfl

/-- For $p = 11$, the choices $q = 3$ and $q = 7$ give the two prime values. -/
@[category test, AMS 11]
theorem prime_values_eleven : primeValues 11 = {13, 17} := by decide

/-- There are at most as many values as smaller primes. -/
@[category API, AMS 11]
theorem a_succ_le (n : ℕ) : a (n + 1) ≤ n := by
  let p := Nat.nth Nat.Prime n
  calc
    a (n + 1) ≤ ((Nat.primesBelow p).image fun q => p + q - 1).card :=
      Finset.card_filter_le _ Nat.Prime
    _ ≤ (Nat.primesBelow p).card := Finset.card_image_le
    _ = n := (Nat.primesBelow_card_eq_primeCounting' p).trans (Nat.primeCounting'_nth_eq n)

/-- "Conjecture: a(n)>0 for all n>2." — Dmitry Kamenetsky -/
@[category research open, AMS 11]
theorem kamenetsky_conjecture (n : ℕ) (hn : 2 < n) : 0 < a n := by
  sorry

end OeisA224748
