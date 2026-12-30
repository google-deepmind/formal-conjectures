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
# Mathoverflow 250504: Sums of a palindrome and a prime

Helfgott proved that every odd number greater than $5$ is the sum of three primes, and Cilleruelo,
Luca, and Baxter proved that every positive integer is the sum of three palindromes.

Is every integer greater than $1$ the sum of a prime and a nonnegative palindrome, that is, a
number whose base-$10$ expansion reads the same forwards and backwards? One-digit numbers and $0$
are counted as palindromes, so for instance $2 = 2 + 0$. The assertion has been checked up to
$10^7$, and comments note that binary problems of this kind look intractable.

*References:*
- [mathoverflow/250504](https://mathoverflow.net/questions/250504).
-/

@[expose] public section

namespace Mathoverflow250504

/-- A nonnegative palindrome: the base-$10$ digits of $n$ read the same forwards and backwards.
This includes $0$ and all one-digit numbers. -/
def IsPalindrome (n : ℕ) : Prop := (Nat.digits 10 n).reverse = Nat.digits 10 n

/-- Is every integer greater than $1$ the sum of a prime and a nonnegative base-$10$
palindrome? -/
@[category research open, question, AMS 11]
theorem mathoverflow_250504 :
    ∀ n : ℕ, 1 < n → ∃ p m : ℕ, p.Prime ∧ IsPalindrome m ∧ n = p + m := by
  sorry

end Mathoverflow250504
