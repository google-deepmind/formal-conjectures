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
# Mathoverflow 368284: An odd solution of $\sigma(\sigma(n)) = \sigma(\sigma(n) - n) + \sigma(n)$

Let $\sigma(n)$ denote the sum of the divisors of $n$. Is there an odd integer $n > 1$ such
that $\sigma(\sigma(n)) = \sigma(\sigma(n) - n) + \sigma(n)$? Even solutions exist, for example
$n = 2$ and $n = 38040$ (OEIS A291881). A comment reports that the only solutions below
$5.7 \cdot 10^9$ are even, and OEIS records that any odd solution is larger than $2 \cdot 10^{11}$.

*References:*
- [mathoverflow/368284](https://mathoverflow.net/questions/368284)
- [OEIS A291881](https://oeis.org/A291881)
-/

@[expose] public section

namespace Mathoverflow368284

open ArithmeticFunction

/-- Is there an odd integer $n > 1$ such that
$\sigma(\sigma(n)) = \sigma(\sigma(n) - n) + \sigma(n)$?
We exclude $n = 1$, as OEIS A291881 does, because it would require evaluating $\sigma(0)$, which
is mathematically undefined. -/
@[category research open, question, AMS 11]
theorem mathoverflow_368284 :
    ∃ n : ℕ, 1 < n ∧ Odd n ∧ sigma 1 (sigma 1 n) = sigma 1 (sigma 1 n - n) + sigma 1 n := by
  sorry

/-- $n = 2$ is an even solution. -/
@[category test, AMS 11]
theorem mathoverflow_368284.test_two :
    sigma 1 (sigma 1 2) = sigma 1 (sigma 1 2 - 2) + sigma 1 2 := by
  decide

end Mathoverflow368284
