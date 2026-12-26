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
# Mathoverflow 511361

For every integer $n > 1$, there exists a prime $p$ with $2n < p < 4n$ such that $p - 2n$ is
also prime.

*References:*
- [mathoverflow/511361](https://mathoverflow.net/questions/511361), asked by user
  [*Hugo Cuellar*](https://mathoverflow.net/users/591861/hugo-cuellar).
-/

@[expose] public section

namespace Mathoverflow511361

/-- For every integer $n > 1$, some prime $p$ strictly between $2n$ and $4n$ differs from $2n$
by a prime. -/
@[category research open, AMS 11]
theorem mathoverflow_511361 :
    ∀ n : ℕ, 1 < n → ∃ p : ℕ, p.Prime ∧ 2 * n < p ∧ p < 4 * n ∧ (p - 2 * n).Prime := by
  sorry

@[category test, AMS 11]
theorem example_two : Nat.Prime 7 ∧ 2 * 2 < 7 ∧ 7 < 4 * 2 ∧ Nat.Prime (7 - 2 * 2) := by
  norm_num

end Mathoverflow511361
