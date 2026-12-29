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
# OEIS A145354

It is conjectured that for every $m \geq 1$ there exist primes $Q$ and $P$ with
$(2m)^2 + 1 \leq Q \leq (2m + 1)^2 - 2m \leq P \leq (2m + 1)^2$.

*References:*
- [OEIS A145354](https://oeis.org/A145354)
-/

@[expose] public section

namespace OeisA145354

/-- For every $m \geq 1$, there are primes in the two specified intervals between
$(2m)^2$ and $(2m + 1)^2$. -/
@[category research open, AMS 11]
theorem exists_primes_between_squares :
    ∀ m : ℕ, 1 ≤ m → ∃ Q P : ℕ, Q.Prime ∧ P.Prime ∧
      (2 * m) ^ 2 + 1 ≤ Q ∧ Q ≤ (2 * m + 1) ^ 2 - 2 * m ∧
      (2 * m + 1) ^ 2 - 2 * m ≤ P ∧ P ≤ (2 * m + 1) ^ 2 := by
  sorry

/-- The primes $5$ and $7$ satisfy the inequalities for $m = 1$. -/
@[category test, AMS 11]
theorem example_one :
    Nat.Prime 5 ∧ Nat.Prime 7 ∧
      (2 * 1) ^ 2 + 1 ≤ 5 ∧ 5 ≤ (2 * 1 + 1) ^ 2 - 2 * 1 ∧
      (2 * 1 + 1) ^ 2 - 2 * 1 ≤ 7 ∧ 7 ≤ (2 * 1 + 1) ^ 2 := by
  norm_num

end OeisA145354
