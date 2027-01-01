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
# Mathoverflow 289554

It is a conjecture that if the Diophantine equation $a^3 + b^3 + c^3 = N$ has a solution in
integers, then the equation $x^3 + y^3 + z^3 + t^3 = N$ has infinitely many solutions in
integers.

*References:*
- [mathoverflow/289554](https://mathoverflow.net/questions/289554)
-/

@[expose] public section

namespace Mathoverflow289554

/--
The set of quadruplets $(x, y, z, t)$ such that $x^3 + y^3 + z^3 + t^3 = N$.
-/
def fourCubes (N : ℤ) : Set (ℤ × ℤ × ℤ × ℤ) :=
  {v | let (x, y, z, t) := v; x^3 + y^3 + z^3 + t^3 = N}

/--
If $a^3 + b^3 + c^3 = N$ has an integer solution, then $x^3 + y^3 + z^3 + t^3 = N$
has infinitely many integer solutions.
-/
@[category research open, AMS 11]
theorem infinitely_many_four_cubes :
    ∀ N : ℤ, (∃ a b c : ℤ, a^3 + b^3 + c^3 = N) → (fourCubes N).Infinite := by
  sorry

end Mathoverflow289554
