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
# OEIS A86986

Let $\sigma(n)$ be the sum of divisors of $n$. We consider numbers $j$ such that $\sigma(j)$
can be represented as $\sum_{i=0}^k \sigma(m+i)$ for some $k > 0$. It is conjectured
that every sufficiently large integer $j$ has its sum of divisors representable as
a sum of consecutive values of the sum-of-divisors function.

*References:*
- [OEIS A86986](https://oeis.org/A86986)
-/

@[expose] public section

namespace OeisA86986

/-- The sum of divisors function $\sigma(n)$. -/
def sigma (n : ℕ) : ℕ := (Nat.divisors n).sum id

/--
Every sufficiently large integer $j$ has a sum of divisors $\sigma(j)$ that can be
represented as a sum of $\ell$ consecutive values of the $\sigma$ function starting at $m$,
where $\ell \geq 2$.
-/
@[category research open, AMS 11]
theorem eventually_sigma_sum_consecutive :
    ∃ J : ℕ, ∀ j : ℕ, J ≤ j → ∃ m l : ℕ, 1 ≤ m ∧ 2 ≤ l ∧
      sigma j = (Finset.range l).sum (fun i => sigma (m + i)) := by
  sorry

end OeisA86986
