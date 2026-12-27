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
# Mathoverflow 308964: Rational points on $x^n + a = y^2$

Is there a rational number $a$ such that, for every integer $n > 4$, the equation
$x^n + a = y^2$ has no rational solutions $x, y$? A comment suggests that $a = 6$ may work,
based on computations, but no proof is given.

*References:*
- [mathoverflow/308964](https://mathoverflow.net/questions/308964)
-/

@[expose] public section

namespace Mathoverflow308964

/-- Is there a rational $a$ such that $x^n + a = y^2$ has no rational solutions for any
integer $n > 4$? -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_308964 :
    ∃ a : ℚ, ∀ n : ℕ, 4 < n → ∀ x y : ℚ, x ^ n + a ≠ y ^ 2 := by
  sorry

end Mathoverflow308964
