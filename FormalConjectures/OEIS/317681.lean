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
# OEIS A317681

The sequence $a(n)$ is defined as the smallest integer $m$ such that $\sigma(m) = n \cdot m / 2$.
This corresponds to the index of multiply perfect numbers for even $n$ and hemiperfect numbers
for odd $n$. It is not known whether $a(n) < a(n+1)$ always holds.

*References:*
- [OEIS A317681](https://oeis.org/A317681)
-/

@[expose] public section

open ArithmeticFunction.sigma

namespace OeisA317681

/-- $LeastAbundancy(n, m)$ asserts that $m$ is the smallest positive integer such that
the abundancy index of $m$ is exactly $n/2$, i.e., $2 \sigma(m) = n \cdot m$. -/
def LeastAbundancy (n m : ℕ) : Prop :=
  0 < m ∧ 2 * σ m = n * m ∧ ∀ m', 0 < m' → 2 * σ m' = n * m' → m ≤ m'

/-- Conjecture that the sequence $a(n)$ is strictly increasing for $n \geq 2$. -/
@[category research open, AMS 11]
theorem least_abundancy_strict_mono :
    ∀ n m m' : ℕ, 2 ≤ n → LeastAbundancy n m → LeastAbundancy (n + 1) m' → m < m' := by
  sorry

end OeisA317681
