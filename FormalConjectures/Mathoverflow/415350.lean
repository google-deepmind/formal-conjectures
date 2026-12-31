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
# Mathoverflow 415350: Positive integer solutions of $x^3 + 1 = (x - k) y^3$

Are there positive integers $x, y, k$ such that $x^3 + 1 = (x - k) y^3$?

The closest example found by the asker is $19^3 + 1 = 20 \cdot 7^3$, where the factor $20$
exceeds $19$. Comments note that $y$ cannot be a prime power in any solution (Tom De Medts),
and that there are no solutions with $1 \leq k \leq 30000$ (castor). The related equation
$x^3 - 1 = (x - k) y^3$ does have the solution $18^3 - 1 = 17 \cdot 7^3$.

*References:*
- [mathoverflow/415350](https://mathoverflow.net/questions/415350).
-/

@[expose] public section

namespace Mathoverflow415350

/-- Are there positive integers $x, y, k$ with $k < x$ such that
$x^3 + 1 = (x - k) y^3$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_415350 :
    ∃ x y k : ℕ, 0 < x ∧ 0 < y ∧ 0 < k ∧ k < x ∧ x ^ 3 + 1 = (x - k) * y ^ 3 := by
  sorry

end Mathoverflow415350
