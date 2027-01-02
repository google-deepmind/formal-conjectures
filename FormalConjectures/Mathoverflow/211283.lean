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
# Mathoverflow 211283: Decreases in the decimal digit sums of successive powers

Let $S(m)$ denote the sum of the decimal digits of $m$. This file asks whether, for every
integer $n\ge 2$ that is not a power of $10$, the inequality $S(n^k)>S(n^{k+1})$ holds for
infinitely many natural numbers $k$.

*References:*
- [mathoverflow/211283](https://mathoverflow.net/questions/211283).
- Asked by [*Alessandro Codenotti*](https://mathoverflow.net/users/49381/alessandro-codenotti).
-/

@[expose] public section

namespace Mathoverflow211283

/-- For every integer $n\ge 2$ that is not a power of $10$, does the decimal digit sum of
$n^k$ strictly decrease from $k$ to $k+1$ for infinitely many $k$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_211283 :
    ∀ n : ℕ, 2 ≤ n → (¬ ∃ j : ℕ, n = 10 ^ j) →
      {k : ℕ | (Nat.digits 10 (n ^ k)).sum > (Nat.digits 10 (n ^ (k + 1))).sum}.Infinite := by
  sorry

end Mathoverflow211283
