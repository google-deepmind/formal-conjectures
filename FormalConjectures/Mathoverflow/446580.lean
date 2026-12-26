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
# Mathoverflow 446580: Even numbers as two squares and two fourth powers

Is every even integer $n > 44$ that is not divisible by $8$ of the form
$x^2 + y^2 + z^4 + t^4$ for integers $x, y, z, t$? The question reports that this holds up to
$10^7$. Zero is allowed for each of $x, y, z, t$.

*References:*
- [mathoverflow/446580](https://mathoverflow.net/questions/446580).
- Asked by [*joro*](https://mathoverflow.net/users/12481/joro).
-/

@[expose] public section

namespace Mathoverflow446580

/-- Is every even integer greater than $44$ and not divisible by $8$ the sum of two squares
and two fourth powers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_446580 :
    ∀ n : ℕ, 44 < n → Even n → ¬ 8 ∣ n →
      ∃ x y z t : ℤ, (n : ℤ) = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4 := by
  sorry

end Mathoverflow446580
