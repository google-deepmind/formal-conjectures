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
# Mathoverflow 512305

Let $\sigma_k(n) = \sum_{d \mid n} d^k$. Is $\sigma_2(2) = 5$ the only prime value of the
diagonal divisor power sum $\sigma_n(n)$ (OEIS A023887)?

*References:*
- [mathoverflow/512305](https://mathoverflow.net/questions/512305)
- [OEIS A023887](https://oeis.org/A023887)
-/

@[expose] public section

open ArithmeticFunction

namespace Mathoverflow512305

/-- The only prime value of $\sigma_n(n)$ is $\sigma_2(2) = 5$. -/
@[category research open, AMS 11]
theorem mathoverflow_512305 :
    ∀ n : ℕ, 1 ≤ n → (sigma n n).Prime → n = 2 := by
  sorry

/-- $\sigma_2(2) = 1 + 4 = 5$ is prime. -/
@[category test, AMS 11]
theorem sigma_two_two : sigma 2 2 = 5 := by decide

/-- $\sigma_4(4) = 1 + 16 + 256 = 273 = 3 \cdot 91$ is not prime. -/
@[category test, AMS 11]
theorem sigma_four_four : sigma 4 4 = 273 := by decide

end Mathoverflow512305
