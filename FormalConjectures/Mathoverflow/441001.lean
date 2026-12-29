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
# Mathoverflow 441001

Let $F_k$ denote the Fibonacci numbers, with $F_0 = 0$ and $F_1 = 1$. The author conjectures
that for every integer $m > 4$ divisible by neither $2$ nor $3$, there exists a positive integer
$n$ such that $F_{m+n} - F_n$ is prime.

*References:*
- [mathoverflow/441001](https://mathoverflow.net/questions/441001), asked by user
  [*user967210*](https://mathoverflow.net/users/479380/user967210).
- [A113188](https://oeis.org/A113188)
-/

@[expose] public section

namespace Mathoverflow441001

/-- For every $m > 4$ divisible by neither $2$ nor $3$, there is a positive integer $n$ such that
$F_{m+n} - F_n$ is prime. -/
@[category research open, AMS 11]
theorem mathoverflow_441001 :
    ∀ m : ℕ, 4 < m → ¬ 2 ∣ m → ¬ 3 ∣ m →
      ∃ n : ℕ, 0 < n ∧ (Nat.fib (m + n) - Nat.fib n).Prime := by
  sorry

/-- For $m = 5$ and $n = 1$, the difference is $F_6 - F_1 = 7$. -/
@[category test, AMS 11]
theorem mathoverflow_441001.test_five : Nat.fib (5 + 1) - Nat.fib 1 = 7 := by
  decide

end Mathoverflow441001
