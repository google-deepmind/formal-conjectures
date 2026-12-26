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
# Mathoverflow 513021

Is $(x, y, z) = (2, 1, 3)$ the unique solution in positive integers to
$x^z + y^y = z^x$ with $x > 1$ and $z > 1$?

The known solution satisfies $2^3 + 1^1 = 3^2 = 9$. The constraints on $x$ and $z$ exclude the
family $(1, y, 1 + y^y)$.

*References:*
- [mathoverflow/513021](https://mathoverflow.net/questions/513021).
-/

@[expose] public section

namespace Mathoverflow513021

/-- Is $(2, 1, 3)$ the only solution in positive integers to $x^z + y^y = z^x$ with
$x > 1$ and $z > 1$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_513021 :
    ∀ x y z : ℕ, 1 < x → 0 < y → 1 < z →
      x ^ z + y ^ y = z ^ x → x = 2 ∧ y = 1 ∧ z = 3 := by
  sorry

@[category test, AMS 11]
theorem known_solution : (2 : ℕ) ^ 3 + 1 ^ 1 = 3 ^ 2 := by
  norm_num

end Mathoverflow513021
