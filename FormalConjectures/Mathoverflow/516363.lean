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
# Mathoverflow 516363

Are there infinitely many $x, y \in \mathbb{N}$ such that $x^3 + y^5$ is prime?

*References:*
- [mathoverflow/516363](https://mathoverflow.net/questions/516363)
-/

@[expose] public section

namespace Mathoverflow516363

/-- There are infinitely many primes of the form $x^3 + y^5$ with $x, y \geq 1$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_516363 :
    {p : ℕ | p.Prime ∧ ∃ x y : ℕ, 1 ≤ x ∧ 1 ≤ y ∧ p = x ^ 3 + y ^ 5}.Infinite := by
  sorry

/-- $1^3 + 1^5 = 2$ is prime. -/
@[category test, AMS 11]
theorem example_one_one : Nat.Prime (1 ^ 3 + 1 ^ 5) := by norm_num

/-- $3^3 + 2^5 = 59$ is prime. -/
@[category test, AMS 11]
theorem example_three_two : Nat.Prime (3 ^ 3 + 2 ^ 5) := by norm_num

end Mathoverflow516363
