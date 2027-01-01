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
# OEIS A028870

The sequence A028870 consists of numbers $k$ such that $k^2 - 2$ is prime.
It is conjectured that there are infinitely many such numbers.

*References:*
- [OEIS A028870](https://oeis.org/A028870)
-/

@[expose] public section

namespace OeisA028870

/-- There are infinitely many natural numbers $k$ such that $k^2 - 2$ is a prime number. -/
@[category research open, AMS 11]
theorem infinitely_many_square_minus_two_prime :
    ∀ N : ℕ, ∃ k : ℕ, N < k ∧ Nat.Prime (k^2 - 2) := by
  sorry

/-- A test proving that for $k=2$, $k^2 - 2 = 2$ is prime. -/
@[category test, AMS 11]
theorem test_k_is_two : Nat.Prime (2^2 - 2) := by
  norm_num

/-- A test proving that for $k=3$, $k^2 - 2 = 7$ is prime. -/
@[category test, AMS 11]
theorem test_k_is_three : Nat.Prime (3^2 - 2) := by
  norm_num

end OeisA028870
