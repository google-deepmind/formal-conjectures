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
# MathOverflow 306174: The equations $x^n + n = y^m$ and $x^n - n = y^m$

Zhi-Hong Sun asked whether the equation $x^n + n = y^m$, with integers $m, n, x, y \ge 2$, has any
solutions besides $5^2 + 2 = 3^3$ and $5^3 + 3 = 2^7$, and whether $x^n - n = y^m$ has any solutions
besides $2^5 - 5 = 3^3$ and $2^7 - 7 = 11^2$. He conjectured in 2013 that there are no other
solutions.

A comment notes that the $abc$ conjecture implies that each equation has only finitely many
solutions.

*References:*
- [MathOverflow 306174](https://mathoverflow.net/questions/306174).
- [Su14] Z.-H. Sun, *On the density of the sumsets $\{a^n + bn\}$ and related questions*,
  [arXiv:1312.1166](https://arxiv.org/abs/1312.1166), Conjecture 1.2.
-/

@[expose] public section

namespace Mathoverflow306174

/-- $5^2 + 2 = 3^3$. -/
@[category test, AMS 11]
theorem solution_plus_one : 5 ^ 2 + 2 = 3 ^ 3 := by norm_num

/-- $5^3 + 3 = 2^7$. -/
@[category test, AMS 11]
theorem solution_plus_two : 5 ^ 3 + 3 = 2 ^ 7 := by norm_num

/-- $2^5 - 5 = 3^3$. -/
@[category test, AMS 11]
theorem solution_minus_one : 2 ^ 5 - 5 = 3 ^ 3 := by norm_num

/-- $2^7 - 7 = 11^2$. -/
@[category test, AMS 11]
theorem solution_minus_two : 2 ^ 7 - 7 = 11 ^ 2 := by norm_num

/--
Are $5^2 + 2 = 3^3$ and $5^3 + 3 = 2^7$ the only solutions of $x^n + n = y^m$ in integers
$m, n, x, y \ge 2$?
-/
@[category research open, question, AMS 11]
theorem mathoverflow_306174 :
    ∀ x n y m : ℕ, 2 ≤ x → 2 ≤ n → 2 ≤ y → 2 ≤ m → x ^ n + n = y ^ m →
      (x = 5 ∧ n = 2 ∧ y = 3 ∧ m = 3) ∨ (x = 5 ∧ n = 3 ∧ y = 2 ∧ m = 7) := by
  sorry

/--
Are $2^5 - 5 = 3^3$ and $2^7 - 7 = 11^2$ the only solutions of $x^n - n = y^m$ in integers
$m, n, x, y \ge 2$? The equation is written as $x^n = y^m + n$ to avoid truncated subtraction.
-/
@[category research open, question, AMS 11]
theorem mathoverflow_306174.variants.minus :
    ∀ x n y m : ℕ, 2 ≤ x → 2 ≤ n → 2 ≤ y → 2 ≤ m → x ^ n = y ^ m + n →
      (x = 2 ∧ n = 5 ∧ y = 3 ∧ m = 3) ∨ (x = 2 ∧ n = 7 ∧ y = 11 ∧ m = 2) := by
  sorry

end Mathoverflow306174
