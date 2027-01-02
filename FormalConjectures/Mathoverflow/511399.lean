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
# Mathoverflow 511399

Is there a triple $a_1, a_2, a_3$ of distinct positive integers such that
$(a_1 x + 1)(a_2 x + 1)(a_3 x + 1)$ is a perfect square for at least six positive integers $x$?
Triples for which the product is a square for five positive integers are known, for example
$(1, 55, 276)$. This is Problem 1.5 of Andrej Dujella's list of open problems in
[Diophantine m-tuples](https://web.math.pmf.unizg.hr/~duje/pdf/open2.pdf).

*References:*
- [mathoverflow/511399](https://mathoverflow.net/questions/511399), asked by user
  [*duje*](https://mathoverflow.net/users/21337/duje).
-/

@[expose] public section

namespace Mathoverflow511399

/-- Is there a triple of distinct positive integers $a_1 < a_2 < a_3$ such that
$(a_1 x + 1)(a_2 x + 1)(a_3 x + 1)$ is a square for at least six positive integers $x$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_511399 :
    ∃ a₁ a₂ a₃ : ℕ, 0 < a₁ ∧ a₁ < a₂ ∧ a₂ < a₃ ∧
      ∃ S : Finset ℕ, S.card = 6 ∧
        ∀ x ∈ S, 0 < x ∧ IsSquare ((a₁ * x + 1) * (a₂ * x + 1) * (a₃ * x + 1)) := by
  sorry

end Mathoverflow511399
