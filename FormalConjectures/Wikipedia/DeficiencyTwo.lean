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
# Odd Numbers of Deficiency Two

The *deficiency* of $n$ is $2n - \sigma(n)$. The numbers of deficiency $2$, i.e. the solutions of
$\sigma(n) + 2 = 2n$, are $3, 10, 136, 32896, 2147516416, \dots$ ([OEIS A191363](https://oeis.org/A191363)).
If $F = 2^{2^k} + 1$ is a Fermat prime, then $(F - 1) F / 2$ has deficiency $2$, and every even
number of deficiency $2$ arises this way. It is conjectured that $3$ is the only odd number of
deficiency $2$.

*References:*
- [OEIS A191363](https://oeis.org/A191363)
- [Wikipedia: Almost perfect number](https://en.wikipedia.org/wiki/Almost_perfect_number)
-/

@[expose] public section

namespace DeficiencyTwo

open scoped ArithmeticFunction.sigma

/--
**Odd numbers of deficiency two.** The only odd $n$ with $\sigma(n) + 2 = 2n$ is $n = 3$.
-/
@[category research open, AMS 11]
theorem odd_deficiency_two (n : ℕ) (hodd : Odd n) (h : σ 1 n + 2 = 2 * n) : n = 3 := by
  sorry

/-- $3$ has deficiency $2$. -/
@[category test, AMS 11]
theorem deficiency_two_three : σ 1 3 + 2 = 2 * 3 := by
  decide

/-- $10$ has deficiency $2$. -/
@[category test, AMS 11]
theorem deficiency_two_ten : σ 1 10 + 2 = 2 * 10 := by
  decide

/-- $136 = 8 \cdot 17$ has deficiency $2$. -/
@[category test, AMS 11]
theorem deficiency_two_136 : σ 1 136 + 2 = 2 * 136 := by
  decide

/-- The odd number $9$ does not have deficiency $2$. -/
@[category test, AMS 11]
theorem not_deficiency_two_nine : ¬ (σ 1 9 + 2 = 2 * 9) := by
  decide

end DeficiencyTwo
