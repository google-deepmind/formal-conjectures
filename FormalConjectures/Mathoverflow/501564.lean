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
# Mathoverflow 501564

Is there a polynomial $f(x, y, n) \in \mathbb{Z}[x, y, n]$ such that an integer $n$ is
nonnegative if and only if there exist integers $x, y$ with $f(x, y, n) = 0$?

This is Open Question A of Prunescu. Here the natural numbers include $0$, consistently with
the near example given in the source:
$n \in \mathbb{N}$ if and only if $x^2 - (4n + 2)y^2 - 1 = 0$ for some integers $x, y$ with
$y \neq 0$.

*References:*
- [mathoverflow/501564](https://mathoverflow.net/questions/501564), asked by user
  [*Pace Nielsen*](https://mathoverflow.net/users/3199/pace-nielsen).
- [Pru] M. Prunescu, *Diophantine definitions in the ring of integers*, linked from the source.
- [MathOverflow 9731](https://mathoverflow.net/questions/9731)
-/

@[expose] public section

namespace Mathoverflow501564

/-- Is there an integer polynomial $f(x, y, n)$ such that, for every integer $n$,
$n \geq 0$ if and only if $f(x, y, n) = 0$ for some integers $x, y$?
The variables of $f$ are ordered as $x, y, n$. -/
@[category research open, question, AMS 11]
theorem mathoverflow_501564 :
    ∃ f : MvPolynomial (Fin 3) ℤ, ∀ n : ℤ,
      (0 ≤ n ↔ ∃ x y : ℤ, MvPolynomial.eval ![x, y, n] f = 0) := by
  sorry

end Mathoverflow501564
