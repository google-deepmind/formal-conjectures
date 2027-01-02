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
# OEIS A117831

Let $S_n$ be the infinite sequence formed by starting with $n$ and repeatedly
reversing the digits and adding 4 to get the next term. It is conjectured that
this process always reaches a cycle for any starting integer $n > 0$.

*References:*
- [OEIS A117831](https://oeis.org/A117831)
-/

@[expose] public section

namespace OeisA117831

/-- Reverses the decimal digits of a natural number. -/
def rev (n : ℕ) : ℕ := Nat.ofDigits 10 (Nat.digits 10 n).reverse

/-- The step function for the sequence: reverse digits and add 4. -/
def f (n : ℕ) : ℕ := rev n + 4

/-- It is conjectured that for every positive integer $n$, the sequence
$f^k(n)$ eventually reaches a cycle. -/
@[category research open, AMS 11 37]
theorem oeis_a117831_conjecture :
    ∀ n : ℕ, 0 < n → ∃ i j : ℕ, i < j ∧ (f^[i] n = f^[j] n) := by
  sorry

/-- Test case: one step from 12 gives 25. -/
@[category test, AMS 11 37]
theorem example_f_twelve : f 12 = 25 := by
  norm_num [f, rev, Nat.ofDigits]

/-- Test case: two steps from 12 gives 56. -/
@[category test, AMS 11 37]
theorem example_f_two_steps : f (f 12) = 56 := by
  change f 25 = 56
  norm_num [f, rev, Nat.ofDigits]

end OeisA117831
