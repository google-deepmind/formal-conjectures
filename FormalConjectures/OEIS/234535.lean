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
# OEIS A234535

Numbers $n$ such that $n-1$ is a divisor of $3^n + 5^n$. It is conjectured that if $n$ is such
that $(n-1) \mid (3^n + 5^n)$ and $(n+1) \mid (3^n + 5^n)$, then $n = 3$.

*References:*
- [OEIS A234535](https://oeis.org/A234535)
-/

@[expose] public section

namespace OeisA234535

/-- If $n > 0$ satisfies $(n-1) \mid (3^n + 5^n)$ and $(n+1) \mid (3^n + 5^n)$, then $n = 3$. -/
@[category research open, AMS 11]
theorem intersection_eq_three :
    ∀ n : Nat, 0 < n → (n - 1) ∣ (3^n + 5^n) → (n + 1) ∣ (3^n + 5^n) → n = 3 := by
  sorry

/-- Verification that $n=3$ satisfies the divisibility conditions. -/
@[category test, AMS 11]
theorem verify_three :
    (3 - 1) ∣ (3^3 + 5^3) ∧ (3 + 1) ∣ (3^3 + 5^3) := by
  constructor
  · have h : 3^3 + 5^3 = 27 + 125 := by norm_num
    rw [h]
    norm_num
  · have h : 3^3 + 5^3 = 152 := by norm_num
    rw [h]
    norm_num

end OeisA234535
