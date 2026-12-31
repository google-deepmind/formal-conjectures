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
# Mathoverflow 376777: Distinctness of products and ratios of totients and divisor sums

Let $\varphi$ be Euler's totient function and let $\sigma(n)=\sum_{d\mid n}d$.
Are the numbers $\varphi(n^2)\sigma(n^2)$, for positive integers $n$, pairwise distinct?
A second question asks the same for the rational numbers $\sigma(n^2)/\varphi(n^2)$.
Zhi-Wei Sun conjectured that both answers are affirmative and verified both up to $10^7$.

*References:*
- [mathoverflow/376777](https://mathoverflow.net/questions/376777).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow376777

/-- Are the values $\varphi(n^2)\sigma(n^2)$ pairwise distinct for positive integers $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_376777 :
    ∀ m n : ℕ, 0 < m → 0 < n →
      (m ^ 2).totient * ArithmeticFunction.sigma 1 (m ^ 2) =
        (n ^ 2).totient * ArithmeticFunction.sigma 1 (n ^ 2) →
      m = n := by
  sorry

/-- Are the rational values $\sigma(n^2)/\varphi(n^2)$ pairwise distinct for positive
integers $n$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_376777.variants.ratio :
    ∀ m n : ℕ, 0 < m → 0 < n →
      (ArithmeticFunction.sigma 1 (m ^ 2) : ℚ) / ((m ^ 2).totient : ℚ) =
        (ArithmeticFunction.sigma 1 (n ^ 2) : ℚ) / ((n ^ 2).totient : ℚ) →
      m = n := by
  sorry

end Mathoverflow376777
