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
# Mathoverflow 203957: Decidability of representation as a sum of three cubes

This file asks whether there is an algorithm that, given an integer $c$, decides whether the
equation $x^3 + y^3 + z^3 = c$ has a solution in integers $x, y, z$.

It is conjectured that every integer $c \not\equiv 4, 5 \pmod 9$ is a sum of three integer cubes.
If that conjecture holds, the problem is decidable.

*References:*
- [mathoverflow/203957](https://mathoverflow.net/questions/203957).
- [mathoverflow/138886](https://mathoverflow.net/questions/138886).
-/

@[expose] public section

namespace Mathoverflow203957

/-- The predicate that $c$ is a sum of three integer cubes. -/
def IsSumOfThreeCubes (c : ℤ) : Prop :=
  ∃ x y z : ℤ, x ^ 3 + y ^ 3 + z ^ 3 = c

/-- Is the set of integers that are sums of three integer cubes decidable? -/
@[category research open, question, AMS 3 11]
theorem mathoverflow_203957 : ComputablePred IsSumOfThreeCubes := by
  sorry

end Mathoverflow203957
