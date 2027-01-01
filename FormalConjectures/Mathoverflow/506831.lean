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
# Mathoverflow 506831

Are there infinitely many $k$ such that $6k - 1$, $6k + 1$ and $12k - 1$ are all prime?
Equivalently, are there infinitely many primes $p$ that are the lower member of a twin prime
pair and for which $2p + 1$ is also prime? This is a special case of Dickson's conjecture.

*References:*
- [mathoverflow/506831](https://mathoverflow.net/questions/506831)
-/

@[expose] public section

namespace Mathoverflow506831

/-- There are infinitely many $k$ such that $6k - 1$, $6k + 1$ and $12k - 1$ are all prime. -/
@[category research open, question, AMS 11]
theorem mathoverflow_506831 :
    {k : ℕ | 1 ≤ k ∧ Nat.Prime (6 * k - 1) ∧ Nat.Prime (6 * k + 1) ∧
      Nat.Prime (12 * k - 1)}.Infinite := by
  sorry

/-- $k = 1$: $5$, $7$ and $11$ are prime. -/
@[category test, AMS 11]
theorem example_one : Nat.Prime (6 * 1 - 1) ∧ Nat.Prime (6 * 1 + 1) ∧ Nat.Prime (12 * 1 - 1) := by
  norm_num

/-- $k = 2$: $11$, $13$ and $23$ are prime. -/
@[category test, AMS 11]
theorem example_two : Nat.Prime (6 * 2 - 1) ∧ Nat.Prime (6 * 2 + 1) ∧ Nat.Prime (12 * 2 - 1) := by
  norm_num

end Mathoverflow506831
