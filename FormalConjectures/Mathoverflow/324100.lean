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
# Mathoverflow 324100: Consecutive integers each having a large prime factor

Let $P(m)$ be the greatest prime factor of $m$. This file asks whether, for every $k \ge 1$,
there exists $n \ge 1$ such that $P(n + i) > \sqrt{n + i}$ for all $i = 1, \dots, k$.
Equivalently, the gaps between consecutive integers whose prime factors are all at most their
square roots are unbounded.

*References:*
- [mathoverflow/324100](https://mathoverflow.net/questions/324100).
- [mathoverflow/255269](https://mathoverflow.net/questions/255269).
- [OEIS A048098](https://oeis.org/A048098) (numbers $m$ with $P(m) \le \sqrt{m}$).
- [OEIS A063539](https://oeis.org/A063539) (numbers $m$ with $P(m) < \sqrt{m}$).
- Asked by [*Penchez*](https://mathoverflow.net/users/136155/penchez).
-/

@[expose] public section

namespace Mathoverflow324100

/-- For every $k \ge 1$, are there $k$ consecutive integers $n + 1, \dots, n + k$, with
$n \ge 1$, each of whose greatest prime factors is strictly larger than its square root? -/
@[category research open, question, AMS 11]
theorem mathoverflow_324100 :
    ∀ k : ℕ, 1 ≤ k → ∃ n : ℕ, 1 ≤ n ∧
      ∀ i : ℕ, 1 ≤ i → i ≤ k →
        Real.sqrt ((n + i : ℕ) : ℝ) < ((n + i).maxPrimeFac : ℝ) := by
  sorry

end Mathoverflow324100
