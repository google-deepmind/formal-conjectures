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
# Odd numbers as sums $a + b$ with $a^2 + b^2$ prime

OEIS A036468 counts, for each $n \ge 1$, the number of representations of the odd number
$2n + 1$ as $a + b$ with $0 < a < b$ such that $a^2 + b^2$ is prime. Zhang Ming-Zhi asked
whether this count is always positive, i.e. whether every odd integer $m > 1$ can be written
as $m = a + b$ with $0 < a < b$ and $a^2 + b^2$ prime. The question is listed as an open
problem by Guy at the end of Section C1, and it has been checked for all $n < 10^7$.

*References:*
- [A036468](https://oeis.org/A036468)
- R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, Section C1.
-/

@[expose] public section

namespace OeisA36468

/-- The number of ways to write $2n+1$ as $x+y$ with $0 < x < y$ and $x^2+y^2$ prime. -/
def a (n : ℕ) : ℕ :=
  ((Finset.range (2 * n + 1) ×ˢ Finset.range (2 * n + 1)).filter
    fun xy ↦ 0 < xy.1 ∧ xy.1 < xy.2 ∧ xy.1 + xy.2 = 2 * n + 1 ∧
      Nat.Prime (xy.1 ^ 2 + xy.2 ^ 2)).card

@[category test, AMS 11]
theorem a_1 : a 1 = 1 := by
  decide +kernel

@[category test, AMS 11]
theorem a_2 : a 2 = 2 := by
  decide +kernel

@[category test, AMS 11]
theorem a_3 : a 3 = 2 := by
  decide +kernel

@[category test, AMS 11]
theorem a_4 : a 4 = 2 := by
  decide +kernel

@[category test, AMS 11]
theorem a_5 : a 5 = 3 := by
  decide +kernel

/--
"Zhang Ming-Zhi [...] asks if $a(m)$ is always $> 0$."
- [OEIS A036468](https://oeis.org/A036468#comments)

Equivalently, is every odd integer $m > 1$ of the form $a + b$ with
$0 < a < b$ and $a^2 + b^2$ prime?
-/
@[category research open, question, AMS 11]
theorem conjecture : ∀ m : ℕ, Odd m → 1 < m →
    ∃ a b : ℕ, 0 < a ∧ a < b ∧ a + b = m ∧ Nat.Prime (a ^ 2 + b ^ 2) := by
  sorry

end OeisA36468
