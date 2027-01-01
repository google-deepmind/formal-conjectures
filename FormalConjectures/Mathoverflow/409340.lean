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
# Mathoverflow 409340: The magic hourglass hyperelliptic equation

Are there rational numbers $x, y$ satisfying
$$y^2 = 49x^{12} - 128x^{11} - 298x^{10} + 320x^9 + 1071x^8 - 1856x^7 + 1140x^6
- 64x^5 - 321x^4 + 192x^3 - 42x^2 + 1$$
with $x \notin \{0, 1, -1\}$? The source derives this equation from a parametrization of
the magic hourglass of squares. The known affine solutions have $x = 0, 1, -1$.

*References:*
- [mathoverflow/409340](https://mathoverflow.net/questions/409340)
-/

@[expose] public section

namespace Mathoverflow409340

/-- The degree $12$ polynomial arising from the magic hourglass of squares. -/
def f (x : ℚ) : ℚ :=
  49 * x ^ 12 - 128 * x ^ 11 - 298 * x ^ 10 + 320 * x ^ 9 + 1071 * x ^ 8 -
    1856 * x ^ 7 + 1140 * x ^ 6 - 64 * x ^ 5 - 321 * x ^ 4 + 192 * x ^ 3 - 42 * x ^ 2 + 1

/-- Is there a rational solution of $y^2 = f(x)$ with $x \notin \{0, 1, -1\}$? -/
@[category research open, question, AMS 11 14]
theorem mathoverflow_409340 :
    ∃ x y : ℚ, x ≠ 0 ∧ x ≠ 1 ∧ x ≠ -1 ∧ y ^ 2 = f x := by
  sorry

/-- The known values $x = 0, 1, -1$ give rational points. -/
@[category test, AMS 11]
theorem mathoverflow_409340.test_known :
    f 0 = 1 ^ 2 ∧ f 1 = 8 ^ 2 ∧ f (-1) = 56 ^ 2 := by
  norm_num [f]

end Mathoverflow409340
