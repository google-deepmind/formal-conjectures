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
# Mathoverflow 481127: Primitive integer solutions of a diagonal quintic equation

Consider the equation $2x^5+3y^5=5z^5$. It has the solutions $(x,y,z)=(1,1,1)$ and
$(-1,-1,-1)$. By Faltings's theorem there are only finitely many primitive integer solutions,
but the complete set of solutions is not known.

*References:*
- [mathoverflow/481127](https://mathoverflow.net/questions/481127).
- Asked by [*ashleigh*](https://mathoverflow.net/users/540663/ashleigh).
-/

@[expose] public section

namespace Mathoverflow481127

/-- The set of primitive integer solutions $(x,y,z)$ of $2x^5+3y^5=5z^5$ with
$xyz\ne0$. -/
def solutions : Set (ℤ × ℤ × ℤ) :=
  {t | 2 * t.1 ^ 5 + 3 * t.2.1 ^ 5 = 5 * t.2.2 ^ 5 ∧
    t.1 * t.2.1 * t.2.2 ≠ 0 ∧
    Int.gcd (Int.gcd t.1 t.2.1 : ℤ) t.2.2 = 1}

def mathoverflow_481127.answer : Set (ℤ × ℤ × ℤ) := sorry

/-- What is the complete set of primitive integer solutions of $2x^5+3y^5=5z^5$ with
$xyz\ne0$? -/
@[category research open, question value, AMS 11 14]
theorem mathoverflow_481127 : solutions = mathoverflow_481127.answer := by
  sorry

end Mathoverflow481127
