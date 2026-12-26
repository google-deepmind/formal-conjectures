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
# Mathoverflow 370047

Let $\sigma(x)$ denote the sum of the positive divisors of $x$. Does the equation
$\sigma(\sigma(x^2))=2x\sigma(x)$ have any odd positive integer solutions? The author
conjectures that it does not. The question arose from considerations of odd perfect numbers.

*References:*
- [mathoverflow/370047](https://mathoverflow.net/questions/370047), asked by user
  [*Jose Arnaldo Bebita Dris*](https://mathoverflow.net/users/10365/jose-arnaldo-bebita-dris).
-/

@[expose] public section

namespace Mathoverflow370047

open ArithmeticFunction

/-- Does $\sigma(\sigma(x^2))=2x\sigma(x)$ have an odd positive integer solution? -/
@[category research open, question, AMS 11]
theorem mathoverflow_370047 :
    ∃ x : ℕ, Odd x ∧ sigma 1 (sigma 1 (x ^ 2)) = 2 * x * sigma 1 x := by
  sorry

/-- The value $x=1$ is not a solution. -/
@[category test, AMS 11]
theorem mathoverflow_370047.test_one :
    sigma 1 (sigma 1 (1 ^ 2)) ≠ 2 * 1 * sigma 1 1 := by
  decide

end Mathoverflow370047
