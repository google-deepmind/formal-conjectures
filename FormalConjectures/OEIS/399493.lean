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
# OEIS A399493

Let $a(1) = a(2) = 1$, and $a(n) = \gcd((n-1)(n-2), a(n-1) + a(n-2))$ for $n > 2$.
It is an open question whether the sequence $a(n)$ is bounded.

*References:*
- [OEIS A399493](https://oeis.org/A399493)
-/

@[expose] public section

namespace OeisA399493

/-- Step function computing adjacent terms $(a(n), a(n+1))$ of the sequence OEIS A399493. -/
def step : ℕ → ℕ × ℕ
  | 0 => (1, 1)
  | 1 => (1, 1)
  | n + 2 =>
    let (u, v) := step (n + 1)
    (v, Nat.gcd ((n + 2) * (n + 1)) (v + u))

/-- The sequence OEIS A399493: $a(1) = a(2) = 1$, and
$a(n) = \gcd((n-1)(n-2), a(n-1) + a(n-2))$ for $n > 2$. -/
def a (n : ℕ) : ℕ := (step n).1

@[category test, AMS 11]
theorem test_a_three : a 3 = 2 := by decide

@[category test, AMS 11]
theorem test_a_four : a 4 = 3 := by decide

@[category test, AMS 11]
theorem test_a_five : a 5 = 1 := by decide

/-- Is the sequence OEIS A399493 bounded? -/
@[category research open, question, AMS 11]
theorem oeis_A399493_bounded : ∃ M : ℕ, ∀ n : ℕ, 1 ≤ n → a n ≤ M := by
  sorry

end OeisA399493
