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
# Sun's 1-3-5 conjecture

Lagrange's four-square theorem states that every natural number $n$ can be written as the sum of
four squares of natural numbers. Zhi-Wei Sun's 1-3-5 conjecture refines this by asserting that
every $n \in \mathbb{N}$ can be written as
$$n = x^2 + y^2 + z^2 + w^2$$
with $x, y, z, w \in \mathbb{N}$ such that $x + 3y + 5z$ is a perfect square.

*References:*
- Zhi-Wei Sun, *Refining Lagrange's four-square theorem*, Journal of Number Theory,
  Vol. 175, 2017, pp. 167–190.
- [arXiv:1604.06723](https://arxiv.org/abs/1604.06723)
-/

@[expose] public section

namespace SunOneThreeFiveConjecture

/-- A representation of $n$ as $x^2 + y^2 + z^2 + w^2$ in $\mathbb{N}$ such that
$x + 3y + 5z$ is a square. -/
def IsOneThreeFiveRep (n x y z w : ℕ) : Prop :=
  n = x ^ 2 + y ^ 2 + z ^ 2 + w ^ 2 ∧ IsSquare (x + 3 * y + 5 * z)

@[category test, AMS 11]
theorem zero_has_rep : IsOneThreeFiveRep 0 0 0 0 0 := by
  exact ⟨by norm_num, ⟨0, by norm_num⟩⟩

@[category test, AMS 11]
theorem one_has_rep : IsOneThreeFiveRep 1 1 0 0 0 := by
  exact ⟨by norm_num, ⟨1, by norm_num⟩⟩

@[category test, AMS 11]
theorem two_has_rep : IsOneThreeFiveRep 2 1 1 0 0 := by
  exact ⟨by norm_num, ⟨2, by norm_num⟩⟩

@[category test, AMS 11]
theorem seven_has_rep : IsOneThreeFiveRep 7 1 1 1 2 := by
  exact ⟨by norm_num, ⟨3, by norm_num⟩⟩

/--
Sun's 1-3-5 conjecture: every natural number $n$ can be written as
$n = x^2 + y^2 + z^2 + w^2$ with $x, y, z, w \in \mathbb{N}$ such that
$x + 3y + 5z$ is a square.
-/
@[category research open, AMS 11]
theorem sun_one_three_five_conjecture (n : ℕ) :
    ∃ x y z w : ℕ, IsOneThreeFiveRep n x y z w := by
  sorry

end SunOneThreeFiveConjecture
