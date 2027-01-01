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
# Mathoverflow 470571

For a natural number $m$, let $J(m) = (2^{m-1}-1) \bmod m^2$, taking the least nonnegative
residue. It is conjectured that $J(n^2+1) < J(n^4+1)$ for every positive even integer $n$.
This implies that $n^4+1$ is never a Wieferich prime for such $n$.

*References:*
- [mathoverflow/470571](https://mathoverflow.net/questions/470571), asked by user
  [*joro*](https://mathoverflow.net/users/12481/joro).
-/

@[expose] public section

namespace Mathoverflow470571

/-- The least nonnegative residue of $2^{m-1}-1$ modulo $m^2$. -/
def J (m : ℕ) : ℕ :=
  (2 ^ (m - 1) - 1) % m ^ 2

/-- For every positive even integer $n$, $J(n^2+1) < J(n^4+1)$. -/
@[category research open, AMS 11]
theorem mathoverflow_470571 :
    ∀ n : ℕ, 0 < n → Even n → J (n ^ 2 + 1) < J (n ^ 4 + 1) := by
  sorry

@[category test, AMS 11]
theorem example_two : J (2 ^ 2 + 1) = 15 ∧ J (2 ^ 4 + 1) = 221 := by
  decide

end Mathoverflow470571
