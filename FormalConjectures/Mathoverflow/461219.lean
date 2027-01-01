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
# Mathoverflow 461219: Divisibility of divisor sums by totients and primality

Let $\sigma(n)$ be the sum of the positive divisors of $n$ and let $\varphi$ be Euler's
totient function. Is it true that, for every integer $n > 1$,
$$\varphi(2n^2) \mid \sigma(4n^2 - 1)$$
only if $2n - 1$ is prime? The question and its cross-post report that no counterexample was found
up to $n = 10^9$.

*References:*
- [mathoverflow/461219](https://mathoverflow.net/questions/461219).
- Asked by [*Aurel-BG*](https://mathoverflow.net/users/504282/aurel-bg).
- [Mathematics Stack Exchange 4815216](https://math.stackexchange.com/questions/4815216).
-/

@[expose] public section

namespace Mathoverflow461219

/-- For every $n > 1$, does $\varphi(2n^2) \mid \sigma(4n^2 - 1)$ imply that $2n - 1$
is prime? -/
@[category research open, question, AMS 11]
theorem mathoverflow_461219 :
    ∀ n : ℕ, 1 < n →
      (2 * n ^ 2).totient ∣ ArithmeticFunction.sigma 1 (4 * n ^ 2 - 1) →
        (2 * n - 1).Prime := by
  sorry

end Mathoverflow461219
