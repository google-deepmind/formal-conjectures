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
# Mathoverflow 418927: Infinitely many integers whose totient divides their divisor sum

Let $\varphi$ be Euler's totient function and let $\sigma(n)$ be the sum of the positive
divisors of $n$. This file asks whether there are infinitely many positive integers $n$ such
that $\varphi(n)$ divides $\sigma(n)$. The first such integers are
$1, 2, 3, 6, 12, 14, 15, 30$.

*References:*
- [mathoverflow/418927](https://mathoverflow.net/questions/418927).
- [OEIS A020492](https://oeis.org/A020492).
- Asked by [*math110*](https://mathoverflow.net/users/38620/math110).
-/

@[expose] public section

namespace Mathoverflow418927

/-- Are there infinitely many positive integers $n$ such that $\varphi(n) \mid \sigma(n)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_418927 :
    {n : ℕ | 0 < n ∧ Nat.totient n ∣ ArithmeticFunction.sigma 1 n}.Infinite := by
  sorry

end Mathoverflow418927
