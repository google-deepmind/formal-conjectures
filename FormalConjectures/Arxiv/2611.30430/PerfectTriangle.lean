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
# Perfect triangles

A *perfect triangle* is a triangle whose sides, medians and area are all integers. Whether a
perfect triangle exists is an open problem. No example is known, and none is isosceles.

The median to the side $a$ of a triangle with sides $a, b, c$ has length $m$ with
$4m^2 = 2b^2 + 2c^2 - a^2$. By Heron's formula, the area $A$ satisfies
$16A^2 = 2(a^2b^2 + b^2c^2 + c^2a^2) - a^4 - b^4 - c^4$. Scaling shows that the problem is the
same for rational sides, medians and area.

*References:*
* R. K. Guy, *Unsolved Problems in Number Theory*, 3rd ed., Springer, 2004, Problem D21.
* Q. Wang, *Signed Admissible Regions and 2-adic Area Obstructions for Perfect Triangles*,
  [arXiv:2611.30430](https://arxiv.org/abs/2611.30430).
* M. Makhul, *No perfect triangle is isosceles*,
  [arXiv:2009.00654](https://arxiv.org/abs/2009.00654).
-/

@[expose] public section

namespace Arxiv.«2611.30430»

/-- `m` is the length of the median to the side `a` of a triangle with sides `a`, `b`, `c`:
$4m^2 = 2b^2 + 2c^2 - a^2$. -/
def IsMedian (a b c m : ℕ) : Prop :=
  4 * m ^ 2 + a ^ 2 = 2 * b ^ 2 + 2 * c ^ 2

/-- `A` is the area of a triangle with sides `a`, `b`, `c`, by Heron's formula:
$16A^2 = 2(a^2b^2 + b^2c^2 + c^2a^2) - a^4 - b^4 - c^4$. -/
def IsArea (a b c A : ℕ) : Prop :=
  16 * A ^ 2 + a ^ 4 + b ^ 4 + c ^ 4 = 2 * (a ^ 2 * b ^ 2 + b ^ 2 * c ^ 2 + c ^ 2 * a ^ 2)

/-- A nondegenerate triangle with integer sides `a`, `b`, `c`, integer medians and integer
area. -/
def IsPerfectTriangle (a b c : ℕ) : Prop :=
  0 < a ∧ 0 < b ∧ 0 < c ∧ a < b + c ∧ b < a + c ∧ c < a + b ∧
    (∃ m, IsMedian a b c m) ∧ (∃ m, IsMedian b c a m) ∧ (∃ m, IsMedian c a b m) ∧
    ∃ A, IsArea a b c A

/-- The right triangle with sides $3, 4, 5$ has area $6$. -/
@[category test, AMS 11 51]
theorem isArea_three_four_five : IsArea 3 4 5 6 := by
  norm_num [IsArea]

/-- Euler's triangle with sides $136, 170, 174$ has integer medians $158, 131, 127$. -/
@[category test, AMS 11 51]
theorem isMedian_euler :
    IsMedian 136 170 174 158 ∧ IsMedian 170 174 136 131 ∧ IsMedian 174 136 170 127 := by
  norm_num [IsMedian]

/-- Does a perfect triangle exist? -/
@[category research open, question, AMS 11 51]
theorem perfect_triangle : ∃ a b c, IsPerfectTriangle a b c := by
  sorry

/-- No perfect triangle is isosceles (Makhul). -/
@[category research solved, AMS 11 51]
theorem perfect_triangle.variants.not_isosceles (a c : ℕ) : ¬ IsPerfectTriangle a a c := by
  sorry

end Arxiv.«2611.30430»
