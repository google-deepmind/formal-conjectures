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
# Mathoverflow 432878

Does there exist a polynomial $P(x, y)$ in two variables with integer coefficients such that,
for every positive integer $n$, $n$ is not a perfect square if and only if there are positive
integers $x, y$ with $P(x, y) = n$? The polynomial may also take nonpositive values.
Such a polynomial exists in three variables, for example
$z^2 (x^2 - z y^2 - 1)^2 + z$.

*References:*
- [mathoverflow/432878](https://mathoverflow.net/questions/432878), asked by user
  [*Prism*](https://mathoverflow.net/users/40002/prism).
-/

@[expose] public section

namespace Mathoverflow432878

/-- Is there a polynomial $P \in \mathbb{Z}[x, y]$ whose positive values on pairs of positive
integers are exactly the positive integers that are not perfect squares? -/
@[category research open, question, AMS 11]
theorem mathoverflow_432878 :
    ∃ P : MvPolynomial (Fin 2) ℤ, ∀ n : ℕ, 0 < n →
      (¬ IsSquare n ↔
        ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ MvPolynomial.eval ![(x : ℤ), (y : ℤ)] P = (n : ℤ)) := by
  sorry

end Mathoverflow432878
