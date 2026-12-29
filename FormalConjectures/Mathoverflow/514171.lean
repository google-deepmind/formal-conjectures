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
# Mathoverflow 514171

For any odd positive integer $n \geq 3$, do there exist positive integers $(x, y, z, w)$ satisfying 
$x^n + y^n + z^n = 4w^n$?

*References:*
- [mathoverflow/514171](https://mathoverflow.net/questions/514171).
-/

@[expose] public section

namespace Mathoverflow514171

/-- For any odd positive integer $n \geq 3$, there exist positive integers $x, y, z, w$ 
such that $x^n + y^n + z^n = 4w^n$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_514171 :
    ∀ n : ℕ, Odd n → 3 ≤ n → ∃ x y z w : ℕ, 
      0 < x ∧ 0 < y ∧ 0 < z ∧ 0 < w ∧ x^n + y^n + z^n = 4 * w^n := by
  sorry

end Mathoverflow514171
