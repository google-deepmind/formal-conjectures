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
# Mathoverflow 443850: Squarefree $p$-smooth values of $p^2 + a^2$

Let $p \geq 31$ be prime. Is there an integer $a < p$ such that $p^2 + a^2$ is squarefree and all
of its prime divisors are less than $p$?

For example, for $p = 31$ one has $31^2 + 5^2 = 986 = 2 \cdot 17 \cdot 29$. A comment reports
that the answer is yes for every prime from $31$ to $3 \cdot 10^6$. Another comment suggests that
the weaker statement without the squarefree condition should follow from results on smooth values
of quadratic polynomials.

*References:*
- [mathoverflow/443850](https://mathoverflow.net/questions/443850).
-/

@[expose] public section

namespace Mathoverflow443850

/-- For every prime $p \geq 31$, is there an integer $a$ with
$0 \leq a < p$ such that $p^2 + a^2$ is squarefree and
every prime divisor of $p^2 + a^2$ is less than $p$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_443850 :
    ∀ p : ℕ, p.Prime → 31 ≤ p →
      ∃ a : ℤ, 0 ≤ a ∧ a < p ∧ Squarefree (p ^ 2 + a ^ 2).natAbs ∧
        ∀ r : ℕ, r.Prime → (r : ℤ) ∣ p ^ 2 + a ^ 2 → r < p := by
  sorry

end Mathoverflow443850
