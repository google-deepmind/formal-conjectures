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
# Mathoverflow 511049

For every integer $m > 1$, if $q = 8m^2 - 8m + 1$ is prime, then $q$ does not divide
$2^m - 1$.

*References:*
- [mathoverflow/511049](https://mathoverflow.net/questions/511049), asked by user
  [*Basanta Pahari*](https://mathoverflow.net/users/117699/basanta-pahari).
-/

@[expose] public section

namespace Mathoverflow511049

/-- For every integer $m > 1$, if $q = 8m^2 - 8m + 1$ is prime, then $q$ does not divide
$2^m - 1$. -/
@[category research open, AMS 11]
theorem mathoverflow_511049 :
    ∀ m : ℕ, 1 < m → Nat.Prime (8 * m ^ 2 - 8 * m + 1) →
      ¬ (8 * m ^ 2 - 8 * m + 1) ∣ (2 ^ m - 1) := by
  sorry

@[category test, AMS 11]
theorem example_two : Nat.Prime (8 * 2 ^ 2 - 8 * 2 + 1) ∧
    ¬ (8 * 2 ^ 2 - 8 * 2 + 1) ∣ (2 ^ 2 - 1) := by
  norm_num

end Mathoverflow511049
