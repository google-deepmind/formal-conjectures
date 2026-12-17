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
# Wolke's conjecture on the density of $\sigma(n)/n$

Let $f(n) = \sigma(n)/n$. The values of $f$ are dense in $[1, \infty)$. Wolke proved in 1977
that for every $a \ge 1$ and $\varepsilon > 0$ the inequality
$|f(n) - a| \le n^{-(0.4 - \varepsilon)}$ has infinitely many solutions $n$, and conjectured that
the exponent $0.4$ can be replaced by $1$.

*Reference:* [Divisor Functions: Train-like Structure and Density Properties](https://arxiv.org/abs/2406.03497)

**Divisor Functions: Train-like Structure and Density Properties**
by *Evelina Dubovski*
-/

@[expose] public section

open scoped ArithmeticFunction.sigma

namespace Arxiv.«2406.03497»

/-- **Wolke's conjecture**: for every real `a ≥ 1` and every `ε > 0`, the inequality
`|σ(n) / n - a| ≤ n ^ (-(1 - ε))` has infinitely many solutions `n`. -/
@[category research open, AMS 11]
theorem wolke_conjecture (a : ℝ) (ha : 1 ≤ a) (ε : ℝ) (hε : 0 < ε) :
    {n : ℕ | 0 < n ∧ |(σ 1 n : ℝ) / n - a| ≤ (n : ℝ) ^ (-(1 - ε))}.Infinite := by
  sorry

end Arxiv.«2406.03497»
