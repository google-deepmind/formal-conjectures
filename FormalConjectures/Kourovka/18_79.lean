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
# Problem 18.79

by D. S. Passman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.79.
-/

@[expose] public section

namespace Kourovka.«18.79»

/--
Let $K[G]$ be the group algebra of the finitely generated group $G$ over the field $K$. Is the
Jacobson radical $J(K[G])$ equal to the join of all nilpotent ideals of the ring?

This is known to be true if $G$ is solvable or linear. Here ideals are two-sided ideals, and an
ideal $I$ is nilpotent if $I^n = 0$ for some positive integer $n$.
-/
@[category research open, question, AMS 16 20]
theorem kourovka_18_79 :
    ∀ (K : Type) (_ : Field K) (G : Type) (_ : Group G), Group.FG G →
      Ring.jacobson (MonoidAlgebra K G) =
        sSup {I : Ideal (MonoidAlgebra K G) |
          I.IsTwoSided ∧ ∃ n : ℕ, 0 < n ∧ I ^ n = ⊥} := by
  sorry

end Kourovka.«18.79»
