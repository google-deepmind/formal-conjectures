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
# Decimal concatenations of consecutive positive integers

For $n\ge 1$, the term $a(n)$ is the decimal concatenation of $1,2,\ldots,n$ in order.
The sequence begins $1,12,123,1234,12345,\ldots$. We set $a(0)=0$ for the empty prefix.

*References:*
- [A007908](https://oeis.org/A007908)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Section A3, p. 15.
-/

@[expose] public section

namespace OeisA7908

/-- Append each successive positive integer using its full decimal width. -/
def a : ℕ → ℕ
  | 0 => 0
  | n + 1 => a n * 10 ^ (Nat.digits 10 (n + 1)).length + (n + 1)

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 12 := by decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 123 := by decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 1234 := by decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 12345 := by decide +kernel

@[category test, AMS 11]
theorem a_9 : a 9 = 123456789 := by decide +kernel

@[category test, AMS 11]
theorem a_10 : a 10 = 12345678910 := by decide +kernel

@[category test, AMS 11]
theorem a_11 : a 11 = 1234567891011 := by decide +kernel

/-- The first term is a unit and the third is composite. -/
@[category test, AMS 11]
theorem early_nonprimes : ¬(a 1).Prime ∧ ¬(a 3).Prime := by
  rw [a_1, a_3]
  norm_num

/-- Appending a positive integer strictly increases the value. -/
@[category API, AMS 11]
theorem a_strictMono : StrictMono a := by
  refine strictMono_nat_of_lt_succ fun n => ?_
  change a n < a n * 10 ^ (Nat.digits 10 (n + 1)).length + (n + 1)
  have h : 0 < (10 : ℕ) ^ (Nat.digits 10 (n + 1)).length := by positivity
  exact lt_of_le_of_lt (Nat.le_mul_of_pos_right (a n) h) (Nat.lt_add_of_pos_right (by omega))

/--
"Charles Nicol and John Selfridge ask if there are infinitely many primes in this sequence -
see the Guy reference."
— [A007908](https://oeis.org/A007908).
-/
@[category research open, question, AMS 11]
theorem infinitely_many_primes :
    {p : ℕ | p.Prime ∧ ∃ n ≥ 1, a n = p}.Infinite := by
  sorry

end OeisA7908
