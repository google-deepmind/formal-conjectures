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
# Mathoverflow 113959

Let $a(n)$ be the largest proper divisor of $n \ge 2$, and define
$f(n) = n + a(n) - 1$. The fixed points of $f$ are exactly the primes. Does iterating $f$
starting from any $n \ge 2$ eventually reach a prime?

*References:*
- [mathoverflow/113959](https://mathoverflow.net/questions/113959), asked by user
  [*Rodrigo A. Pérez*](https://mathoverflow.net/users/13923/rodrigo-a-p%c3%a9rez).
- [OEIS A166250](https://oeis.org/A166250)
-/

@[expose] public section

namespace Mathoverflow113959

/-- The map $f(n) = n + n / p - 1$, where $p$ is the smallest prime divisor of $n$.
For $n \ge 2$, $n / p$ is the largest proper divisor of $n$. -/
def f (n : ℕ) : ℕ := n + n / n.minFac - 1

/-- The value $f(100) = 149$ given in the source. -/
@[category test, AMS 11]
theorem f_100 : f 100 = 149 := by
  decide +kernel

/-- For every $n \ge 2$, does some iterate of $f$ applied to $n$ give a prime? -/
@[category research open, question, AMS 11 37]
theorem mathoverflow_113959 :
    ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, (f^[k] n).Prime := by
  sorry

end Mathoverflow113959
