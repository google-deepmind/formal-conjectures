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
# OEIS A210245

Let $s(n) = \sum_{k=0}^\infty \frac{(-1)^k k^n}{2^k}$. It is conjectured that $s(n) \neq 0$ for all
$n \in \mathbb{N}$, and that the sign of $s(n)$ is equal to the sign of
$\cos((n+1) \arctan(\pi / \log(2)))$.

*References:*
- [OEIS A210245](https://oeis.org/A210245)
-/

@[expose] public section

namespace OeisA210245

/-- The series $s(n) = \sum_{k=0}^\infty \frac{(-1)^k k^n}{2^k}$ is never zero for any $n \in \mathbb{N}$. -/
@[category research open, AMS 11 33]
theorem polylog_alternating_ne_zero :
    ∀ n : ℕ, (∑' k : ℕ, ((-1 : ℝ)^k * (k : ℝ)^n / 2^k)) ≠ 0 := by
  sorry

end OeisA210245
