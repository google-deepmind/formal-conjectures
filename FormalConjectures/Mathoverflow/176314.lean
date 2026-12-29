/-
Copyright 2025 The Formal Conjectures Authors.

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
# Mathoverflow 176314

Is there an integer $k$ that cannot be written as $k = x^4 + y^4 - z^3$ with integers
$x, y, z$ (possibly negative)? The source shows that there is no local obstruction modulo any
nonzero integer.

*References:*
- [mathoverflow/176314](https://mathoverflow.net/questions/176314), asked by user
  [*zeb*](https://mathoverflow.net/users/2363/zeb).
-/

@[expose] public section

namespace Mathoverflow176314

/-- Is there an integer that is not the sum of two fourth powers minus a cube? -/
@[category research open, question, AMS 11]
theorem mathoverflow_176314 :
    ∃ k : ℤ, ∀ x y z : ℤ, x ^ 4 + y ^ 4 ≠ z ^ 3 + k := by
  sorry

end Mathoverflow176314
