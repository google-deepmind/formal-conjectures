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
# Mathoverflow 514531

Is $51$ the sum of three rational fourth powers? Equivalently, do there exist integers
$x, y, z, t$, not all zero, such that $x^4 + y^4 + z^4 = 51 t^4$?
No local obstruction rules such a representation out, and no solution is known.

*References:*
- [mathoverflow/514531](https://mathoverflow.net/questions/514531)
-/

@[expose] public section

namespace Mathoverflow514531

/-- $51$ is the sum of three rational fourth powers. -/
@[category research open, question, AMS 11]
theorem mathoverflow_514531 : ∃ x y z : ℚ, x ^ 4 + y ^ 4 + z ^ 4 = 51 := by
  sorry

/-- The equivalent integer form: a nontrivial integer solution of
$x^4 + y^4 + z^4 = 51 t^4$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_514531.variants.integers :
    ∃ x y z t : ℤ, ¬(x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0) ∧
      x ^ 4 + y ^ 4 + z ^ 4 = 51 * t ^ 4 := by
  sorry

end Mathoverflow514531
