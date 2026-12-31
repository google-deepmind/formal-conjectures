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
# Mathoverflow 446469: Odd integers as two squares and two fourth powers

Is every odd integer greater than $599$ of the form $x^2 + y^2 + z^4 + t^4$ with integers
$x, y, z, t$? The asker also asks whether every positive integer congruent to $1$ modulo $4$
has this form. The question reports that both statements were checked up to $10^8$.
Zero is allowed for each of $x, y, z, t$.

*References:*
- [mathoverflow/446469](https://mathoverflow.net/questions/446469).
- Asked by [*joro*](https://mathoverflow.net/users/12481/joro).
-/

@[expose] public section

namespace Mathoverflow446469

/-- Is every positive integer congruent to $1$ modulo $4$ the sum of two integer squares and
two integer fourth powers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_446469.parts.i :
    ∀ a : ℕ, ∃ x y z t : ℤ, (4 * a + 1 : ℤ) = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4 := by
  sorry

/-- Is every odd integer greater than $599$ the sum of two integer squares and two integer
fourth powers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_446469.parts.ii :
    ∀ a : ℕ, 299 < a →
      ∃ x y z t : ℤ, (2 * a + 1 : ℤ) = x ^ 2 + y ^ 2 + z ^ 4 + t ^ 4 := by
  sorry

end Mathoverflow446469
