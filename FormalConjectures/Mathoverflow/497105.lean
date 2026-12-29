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
# Mathoverflow 497105

Is $\gcd(2^n - 5, 3^n - 7) = 1$ for every positive integer $n$?

*References:*
- [mathoverflow/497105](https://mathoverflow.net/questions/497105), asked by user
  [*mathematician123*](https://mathoverflow.net/users/40862145/mathematician123).
-/

@[expose] public section

namespace Mathoverflow497105

/-- Is $\gcd(2^n - 5, 3^n - 7) = 1$ for every positive integer $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_497105 :
    ∀ n : ℕ, 1 ≤ n → Int.gcd ((2 : ℤ) ^ n - 5) ((3 : ℤ) ^ n - 7) = 1 := by
  sorry

/-- The equality holds for $n = 10$. -/
@[category test, AMS 11]
theorem example_ten : Int.gcd ((2 : ℤ) ^ 10 - 5) ((3 : ℤ) ^ 10 - 7) = 1 := by
  decide

end Mathoverflow497105
