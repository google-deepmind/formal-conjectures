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
# Mathoverflow 516368: A digit-sum strengthening of the upper Oppermann inequality

For $n\ge 1$, let $P(n)$ be the smallest prime strictly greater than $n^2$, and let $s_2(n)$ be
the number of $1$'s in the binary expansion of $n$. The source asks about the inequality
$P(n)<n^2+n-s_2(n)$ for $n\ge 10$, which is equivalent to $P(n)-n^2<\nu_2(n!)$.
Since $s_2(n)\ge 1$, it implies the upper half of Oppermann's conjecture.
The source reports no counterexample for $10\le n\le 10^7$.

*References:*
- [mathoverflow/516368](https://mathoverflow.net/questions/516368).
- Asked by [*Emmanuel Jorge Lorente Ginarte*](https://mathoverflow.net/users/601635).
-/

@[expose] public section

namespace Mathoverflow516368

/-- The smallest prime strictly greater than $n^2$. -/
noncomputable def P (n : ℕ) : ℕ := sInf {p : ℕ | p.Prime ∧ n ^ 2 < p}

/-- For every $n\ge 10$, the smallest prime greater than $n^2$ is less than
$n^2+n-s_2(n)$, where $s_2(n)$ is the binary digit sum of $n$. -/
@[category research open, AMS 11]
theorem mathoverflow_516368 :
    ∀ n : ℕ, 10 ≤ n → P n + (Nat.digits 2 n).sum < n ^ 2 + n := by
  sorry

end Mathoverflow516368
