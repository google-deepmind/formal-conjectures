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
# Mathoverflow 418058: Representing $12n+5$ as $2x^2+5y^2+9z^2+xyz$

Zhi-Wei Sun asked whether every natural number of the form $12n+5$ can be written as
$2x^2+5y^2+9z^2+xyz$ with nonnegative integers $x,y,z$. Sun expected a positive answer and
verified it for all $n\le 10^6$.

*References:*
- [mathoverflow/418058](https://mathoverflow.net/questions/418058).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
-/

@[expose] public section

namespace Mathoverflow418058

/-- Can every number $12n+5$, with $n\ge 0$, be written as $2x^2+5y^2+9z^2+xyz$
with nonnegative integers $x,y,z$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_418058 :
    ∀ n : ℕ, ∃ x y z : ℕ, 12 * n + 5 = 2 * x ^ 2 + 5 * y ^ 2 + 9 * z ^ 2 + x * y * z := by
  sorry

/-- The example $252365=2\cdot 32^2+5\cdot 126^2+9\cdot 39^2+32\cdot 126\cdot 39$. -/
@[category test, AMS 11]
theorem mathoverflow_418058.test_example :
    12 * 21030 + 5 = 2 * 32 ^ 2 + 5 * 126 ^ 2 + 9 * 39 ^ 2 + 32 * 126 * 39 := by
  norm_num

end Mathoverflow418058
