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
# Mathoverflow 507351

Let $\sigma_2(n)$ be the sum of the squares of the divisors of $n$. For an integer $n \geq 2$,
let $A = \sigma_2(|n - \sigma_2(n)|)$. It is conjectured that whenever $\sqrt{A-1}$ is an
integer, that integer is prime.

*References:*
- [mathoverflow/507351](https://mathoverflow.net/questions/507351), asked by user
  [*Craw Craw*](https://mathoverflow.net/users/499349/craw-craw).
-/

@[expose] public section

namespace Mathoverflow507351

/-- The value $A = \sigma_2(|n - \sigma_2(n)|)$. -/
def A (n : ℕ) : ℕ :=
  ArithmeticFunction.sigma 2 ((n : ℤ) - (ArithmeticFunction.sigma 2 n : ℤ)).natAbs

/-- If $A - 1$ is the square of a natural number $k$, then $k$ is prime. -/
@[category research open, AMS 11]
theorem mathoverflow_507351 :
    ∀ n : ℕ, 2 ≤ n → ∀ k : ℕ, (A n : ℤ) - 1 = (k : ℤ) ^ 2 → k.Prime := by
  sorry

@[category test, AMS 11]
theorem example_two : (A 2 : ℤ) - 1 = (3 : ℤ) ^ 2 ∧ Nat.Prime 3 := by
  decide

end Mathoverflow507351
