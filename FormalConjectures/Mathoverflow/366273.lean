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
# Mathoverflow 366273

Alkan conjectures that every even integer, positive or negative, can be represented as
$x^2(x-1)+y^2(y-1)+z^2(z-1)$ with integers $x,y,z$. He also conjectures that every even
integer has infinitely many such representations.

*References:*
- [mathoverflow/366273](https://mathoverflow.net/questions/366273), asked by user
  [*Alkan*](https://mathoverflow.net/users/161528/alkan).
- [A336205](https://oeis.org/A336205)
-/

@[expose] public section

namespace Mathoverflow366273

/-- Every even integer is $x^2(x-1)+y^2(y-1)+z^2(z-1)$ for some integers $x,y,z$. -/
@[category research open, AMS 11]
theorem mathoverflow_366273 :
    ∀ k : ℤ, Even k → ∃ x y z : ℤ,
      k = x ^ 2 * (x - 1) + y ^ 2 * (y - 1) + z ^ 2 * (z - 1) := by
  sorry

/-- Every even integer has infinitely many representations as
$x^2(x-1)+y^2(y-1)+z^2(z-1)$ with integers $x,y,z$. -/
@[category research open, AMS 11]
theorem mathoverflow_366273.variants.infinitely_many :
    ∀ k : ℤ, Even k → {t : ℤ × ℤ × ℤ |
      k = t.1 ^ 2 * (t.1 - 1) + t.2.1 ^ 2 * (t.2.1 - 1) +
        t.2.2 ^ 2 * (t.2.2 - 1)}.Infinite := by
  sorry

/-- The representation of $326$ given in the comments on the source. -/
@[category test, AMS 11]
theorem mathoverflow_366273.test_326 :
    (326 : ℤ) = (-1752) ^ 2 * (-1752 - 1) + 698 ^ 2 * (698 - 1) +
      1715 ^ 2 * (1715 - 1) := by
  norm_num

end Mathoverflow366273
