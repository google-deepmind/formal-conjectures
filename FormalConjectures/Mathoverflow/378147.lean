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
# Mathoverflow 378147: Growth of a restricted divisor sum

For natural numbers $m$ and $k$, let $D_m(k)$ be the number of divisors $d > 1$ of $k$ with
$d \equiv 1 \pmod m$. This file asks whether
$$a_n = 1 + \sum_{0 \le j < n} D_{2j+1}(n-j)$$
tends to infinity as $n \to \infty$.

*References:*
- [mathoverflow/378147](https://mathoverflow.net/questions/378147).
- Asked by [*Nick Belane*](https://mathoverflow.net/users/165036/nick-belane).
-/

@[expose] public section

namespace Mathoverflow378147

open Filter

/-- The number of divisors $d > 1$ of $k$ satisfying $d \equiv 1 \pmod m$. -/
def D (m k : ℕ) : ℕ :=
  (k.divisors.filter fun d => 1 < d ∧ Nat.ModEq m d 1).card

/-- The sequence $a_n = 1 + \sum_{0 \le j < n} D_{2j+1}(n-j)$. -/
def a (n : ℕ) : ℕ :=
  1 + ∑ j ∈ Finset.range n, D (2 * j + 1) (n - j)

/-- Does $a_n$ tend to infinity as $n \to \infty$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_378147 :
    Tendsto a atTop atTop := by
  sorry

end Mathoverflow378147
