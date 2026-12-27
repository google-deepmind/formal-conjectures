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
# Mathoverflow 473086: Size of sets whose sumset contains the first squares

If $A$ is a set of integers and $A + A$ contains $\{1^2, 2^2, \ldots, n^2\}$, then
$|A| > n^{0.666}$ for all sufficiently large $n$. The question is whether this improves to
$|A| > n^{1-\varepsilon}$ for every $\varepsilon > 0$ and all sufficiently large $n$.
Infinite sets trivially satisfy the lower bound, so it suffices to consider finite sets.

*References:*
- [mathoverflow/473086](https://mathoverflow.net/questions/473086).
- Asked by [*Curious*](https://mathoverflow.net/users/529553/curious).
-/

@[expose] public section

namespace Mathoverflow473086

open scoped Pointwise

/-- Is it true that for every $\varepsilon > 0$, for all sufficiently large $n$, every finite
set $A$ of integers such that $A + A$ contains $1^2, \ldots, n^2$ has more than
$n^{1-\varepsilon}$ elements? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_473086 :
    ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
      ∀ A : Finset ℤ,
        (∀ k : ℕ, 1 ≤ k → k ≤ n → (k : ℤ) ^ 2 ∈ A + A) →
          (n : ℝ) ^ (1 - ε) < (A.card : ℝ) := by
  sorry

end Mathoverflow473086
