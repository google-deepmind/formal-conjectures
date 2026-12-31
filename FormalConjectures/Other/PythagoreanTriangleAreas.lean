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
# Areas of Pythagorean triangles with a common hypotenuse

A Pythagorean triangle has positive integer legs $a$ and $b$ and hypotenuse $c$
with $a^2 + b^2 = c^2$. Its area is $ab/2$.

No three such triangles on one hypotenuse have areas $A_1, A_2, A_3$ with
$A_1 + A_2 = A_3$. The two summands need not be distinct triangles, so this
includes $2A_1 = A_3$. Swapping the two legs does not change the area.
The triangles need not be primitive.

A zero leg is excluded. Its area is $0$, and then $0 + A = A$.

A $3 \times 3$ magic square of distinct positive squares would give four such
triangles on one hypotenuse, with areas satisfying $A_1 + A_2 = A_3$ and
$A_1 - A_2 = A_4$. The three-triangle claim is the more general statement.
Proving it would rule out a magic square of squares.

*References:*
* [Formal Conjectures, issue 8274](https://github.com/google-deepmind/formal-conjectures/issues/8274)
* [Magic square of squares](https://en.wikipedia.org/wiki/Magic_square_of_squares)
* [Discordance Impedes Square Magic](https://mathpages.com/home/kmath511/kmath511.htm)
* [Three Pythagorean triangles, Ed Pegg](https://mathpuzzle.com/Hesspythag.htm)
-/

@[expose] public section

namespace PythagoreanTriangleAreas

/-- A Pythagorean triangle with positive integer legs `a` and `b` and hypotenuse `c`.

`PythagoreanTriple` is the same equation on `ℤ`, and it holds for a zero leg.
Those legs are excluded here.
-/
def IsPythagoreanTriangle (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ PythagoreanTriple a b c

/--
No three Pythagorean triangles on a hypotenuse $c$ have areas $A_1, A_2, A_3$
with $A_1 + A_2 = A_3$.

The product of the legs is twice the area, so the claim is
$a_1 b_1 + a_2 b_2 \ne a_3 b_3$.
The summands may be the same triangle.
-/
@[category research open, AMS 11]
theorem no_three_pythagorean_area_sum (c a₁ b₁ a₂ b₂ a₃ b₃ : ℕ)
    (h₁ : IsPythagoreanTriangle a₁ b₁ c) (h₂ : IsPythagoreanTriangle a₂ b₂ c)
    (h₃ : IsPythagoreanTriangle a₃ b₃ c) : a₁ * b₁ + a₂ * b₂ ≠ a₃ * b₃ := by
  sorry

/-- The triangle with sides $3, 4, 5$ is Pythagorean, in either leg order. -/
@[category test, AMS 11]
theorem isPythagoreanTriangle_three_four_five :
    IsPythagoreanTriangle 3 4 5 ∧ IsPythagoreanTriangle 4 3 5 := by
  unfold IsPythagoreanTriangle PythagoreanTriple
  decide

/-- A zero leg is not a Pythagorean triangle. -/
@[category test, AMS 11]
theorem not_isPythagoreanTriangle_zero_leg : ¬ IsPythagoreanTriangle 0 5 5 := by
  unfold IsPythagoreanTriangle PythagoreanTriple
  decide

/-- Hypotenuse $65$ carries four Pythagorean triangles, including non-primitive ones.
The leg products of $(16, 63)$ and $(33, 56)$ do not sum to the leg product of $(25, 60)$. -/
@[category test, AMS 11]
theorem hypotenuse_65 : IsPythagoreanTriangle 16 63 65 ∧ IsPythagoreanTriangle 33 56 65 ∧
    IsPythagoreanTriangle 25 60 65 ∧ IsPythagoreanTriangle 39 52 65 ∧
    16 * 63 + 33 * 56 ≠ 25 * 60 := by
  unfold IsPythagoreanTriangle PythagoreanTriple
  decide

end PythagoreanTriangleAreas
