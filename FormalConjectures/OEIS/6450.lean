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
# Prime-indexed primes

Writing $p_n$ for the $n$-th prime with $p_1 = 2$, the prime-indexed primes form the
sequence $a(n) = p_{p_n}$. Sun's analogue of Firoozbakht's conjecture concerns the
successive roots $\sqrt[n]{a(n)}$.

*References:*
- [A006450](https://oeis.org/A006450)
-/

@[expose] public section

namespace OeisA6450

/-- The prime of index $p_n$ for $n \ge 1$, extended by $a(0) = 0$. -/
noncomputable def a : ℕ → ℕ
  | 0 => 0
  | m + 1 => Nat.nth Nat.Prime (Nat.nth Nat.Prime m - 1)

@[category test, AMS 11]
theorem a_1 : a 1 = 3 := by simp [a]

@[category test, AMS 11]
theorem a_2 : a 2 = 5 := by simp [a]

@[category test, AMS 11]
theorem a_3 : a 3 = 11 := by simp [a]

@[category test, AMS 11]
theorem a_4 : a 4 = 17 := by simp [a]

@[category test, AMS 11]
theorem a_5 : a 5 = 31 := by simp [a]

@[category test, AMS 11]
theorem a_0 : a 0 = 0 := rfl

@[category test, AMS 11]
theorem a_succ_prime (m : ℕ) : (a (m + 1)).Prime := by simp [a]

@[category test, AMS 11]
theorem first_comparison : a 2 ^ 1 < a 1 ^ 2 := by norm_num [a_1, a_2]

@[category test, AMS 11]
theorem comparison_fails_at_zero : ¬ a 1 ^ 0 < a 0 ^ 1 := by simp [a_0]

/--
"I conjecture that the sequence a(n)^(1/n) (n = 1,2,3,...) is strictly decreasing."
– Zhi-Wei Sun, August 17, 2015, [A006450](https://oeis.org/A006450).

For $n \ge 1$, raising both roots to the power $n(n+1)$ gives the equivalent inequality
$a(n+1)^n < a(n)^{n+1}$.
-/
@[category research open, AMS 11]
theorem superprime_firoozbakht (n : ℕ) (hn : 1 ≤ n) :
    a (n + 1) ^ n < a n ^ (n + 1) := by
  sorry

end OeisA6450
