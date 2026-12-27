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
# Mathoverflow 476578: Rational values of the ratio of the divisor sum to Euler's totient

Let $\sigma(n)$ be the sum of the positive divisors of $n$ and let $\varphi$ be Euler's totient
function. For every positive integer $n$, $\sigma(n)/\varphi(n)$ is a rational number at least
$1$. Zhi-Wei Sun conjectured that every rational number at least $1$ arises in this way.

*References:*
- [mathoverflow/476578](https://mathoverflow.net/questions/476578).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow476578

/-- Sun's conjecture: the set of values $\sigma(n)/\varphi(n)$ for positive integers $n$ is equal
to the set of all rational numbers at least $1$. -/
@[category research open, AMS 11]
theorem mathoverflow_476578 :
    {r : ℚ | ∃ n : ℕ, 0 < n ∧
      r = (ArithmeticFunction.sigma 1 n : ℚ) / (Nat.totient n : ℚ)} =
      {r : ℚ | 1 ≤ r} := by
  sorry

end Mathoverflow476578
