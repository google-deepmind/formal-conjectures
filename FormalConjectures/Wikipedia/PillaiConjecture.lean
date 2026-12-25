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
# Pillai's Conjecture

For every positive integer $k$, the equation $x^a - y^b = k$ has only finitely many solutions
in integers $x, a, y, b > 1$.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Catalan%27s_conjecture#Pillai's_conjecture)
- Pillai, S. S. (1936). "On the equation $x^a - y^b = c$". Journal of the Indian Mathematical
  Society. 2: 119–122.
-/

@[expose] public section

namespace PillaiConjecture

/-- A quadruple $(x, a, y, b)$ is a solution for the difference $k$ if $x, a, y, b > 1$ and
$x^a = y^b + k$. -/
def IsPillaiSolution (k x a y b : ℕ) : Prop :=
  1 < x ∧ 1 < a ∧ 1 < y ∧ 1 < b ∧ x ^ a = y ^ b + k

/-- The set of solutions $(x, a, y, b)$ to $x^a - y^b = k$ with $x, a, y, b > 1$. -/
def solutionSet (k : ℕ) : Set (ℕ × ℕ × ℕ × ℕ) :=
  {p | IsPillaiSolution k p.1 p.2.1 p.2.2.1 p.2.2.2}

@[category test, AMS 11]
theorem test_catalan_solution :
    IsPillaiSolution 1 3 2 2 3 := by
  norm_num [IsPillaiSolution]

@[category test, AMS 11]
theorem test_another_solution :
    IsPillaiSolution 7 2 4 3 2 := by
  norm_num [IsPillaiSolution]

/--
Pillai's conjecture: for every positive integer $k$, the equation $x^a - y^b = k$ has only
finitely many solutions in integers $x, a, y, b > 1$.
-/
@[category research open, AMS 11]
theorem pillai_conjecture :
    ∀ k : ℕ, 0 < k → (solutionSet k).Finite := by
  sorry

end PillaiConjecture
