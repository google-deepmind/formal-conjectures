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
# Mathoverflow 518350

Let $M$ be an $n \times (n+1)$ matrix such that every row contains each of $1, \ldots, n+1$
exactly once, with no condition on the columns. Is there always an injective choice of columns
$j$ such that the entries $M(k, j(k))$ are all distinct? The question asks whether there is a
counterexample.

*References:*
- [mathoverflow/518350](https://mathoverflow.net/questions/518350), asked by user
  [*Dominic van der Zypen*](https://mathoverflow.net/users/8628/dominic-van-der-zypen).
-/

@[expose] public section

namespace Mathoverflow518350

/-- The matrix $M$ has a selection of one entry from each row, in distinct columns, such that
the selected entries are distinct. -/
def HasTransversal {n : ℕ} (M : Matrix (Fin n) (Fin (n + 1)) (Fin (n + 1))) : Prop :=
  ∃ j : Fin n → Fin (n + 1), Function.Injective j ∧ Function.Injective (fun k => M k (j k))

/-- Is there an $n \times (n+1)$ matrix whose rows are all permutations of $1, \ldots, n+1$,
but which has no transversal with distinct entries? Here the symbols and indices are relabelled
as $\{0, \ldots, n\}$. -/
@[category research open, question, AMS 5]
theorem mathoverflow_518350 :
    ∃ (n : ℕ) (M : Matrix (Fin n) (Fin (n + 1)) (Fin (n + 1))),
      (∀ k, Function.Bijective (M k)) ∧ ¬ HasTransversal M := by
  sorry

end Mathoverflow518350
