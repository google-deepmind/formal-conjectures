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
# Mathoverflow 519878

For $n \ge 2$, let $P(n)$ and $p(n)$ be the largest and smallest prime factors of $n$, and define
$$f(n) = n + P(n) - p(n).$$
The fixed points of $f$ are exactly the prime powers. Does iterating $f$ from any $n \ge 2$
eventually reach a prime power?

*References:*
- [mathoverflow/519878](https://mathoverflow.net/questions/519878), asked by user
  [*Top Market*](https://mathoverflow.net/users/606587/top-market).
- [Mathematics Stack Exchange 5158860](https://math.stackexchange.com/questions/5158860)
- [OEIS A403963](https://oeis.org/A403963)
-/

@[expose] public section

namespace Mathoverflow519878

/-- The map $f(n) = n + P(n) - p(n)$, where $P(n)$ and $p(n)$ are the largest and smallest
prime factors of $n$. -/
def f (n : ℕ) : ℕ := n + n.maxPrimeFac - n.minFac

/-- Starting from $90$, two steps reach the prime power $121$. -/
@[category test, AMS 11]
theorem f_f_90 : f^[2] 90 = 121 := by
  decide +kernel

/-- For every $n \ge 2$, does some iterate of $f$ applied to $n$ give a prime power? -/
@[category research open, question, AMS 11 37]
theorem mathoverflow_519878 :
    ∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, IsPrimePow (f^[k] n) := by
  sorry

end Mathoverflow519878
