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
# Mathoverflow 450685: A generalization of the Diophantine $m$-tuple problem

Are there distinct positive integers $a_1, a_2, a_3, b_1, b_2, b_3$ such that $a_i b_j + 1$ is a
perfect square for all $1 \leq i, j \leq 3$?

Unlike a Diophantine $m$-tuple, no condition is imposed on $a_i a_j + 1$ or $b_i b_j + 1$. The
asker checked that any solution must have a member larger than $50000$, and a comment reports that
any solution must have a member larger than $10^7$.

*References:*
- [mathoverflow/450685](https://mathoverflow.net/questions/450685).
-/

@[expose] public section

namespace Mathoverflow450685

/-- Are there distinct positive integers $a_1, a_2, a_3, b_1, b_2, b_3$ such that $a_i b_j + 1$ is
a perfect square for all $1 \leq i, j \leq 3$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_450685 :
    ∃ a b : Fin 3 → ℕ, (∀ i, 0 < a i) ∧ (∀ j, 0 < b j) ∧
      ({a 0, a 1, a 2, b 0, b 1, b 2} : Finset ℕ).card = 6 ∧
      ∀ i j, IsSquare (a i * b j + 1) := by
  sorry

end Mathoverflow450685
