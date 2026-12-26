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
# Problem 18.43

by I. Kapovich

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.43.
-/

@[expose] public section

namespace Kourovka.«18.43»

open Matrix

/-- The value $w(A, B)$ of a word $w$ in the free group $F(a, b)$ on two matrices $A, B$. -/
def evalWord {Γ : Type} [Group Γ] (w : FreeGroup (Fin 2)) (A B : Γ) : Γ :=
  FreeGroup.lift (fun i => if i = 0 then A else B) w

/--
a) Do there exist elements $u, v$ of a $2$-generator free group $F(a, b)$ such that $u, v$ are
not conjugate in $F(a, b)$ but for any matrices $A, B \in GL(3, \mathbb{C})$ we have
$\operatorname{trace}(u(A, B)) = \operatorname{trace}(v(A, B))$?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_43a :
    ∃ u v : FreeGroup (Fin 2), ¬ IsConj u v ∧
      ∀ A B : GL (Fin 3) ℂ,
        Matrix.trace (evalWord u A B).val = Matrix.trace (evalWord v A B).val := by
  sorry

/--
b) The same question if we replace $GL(3, \mathbb{C})$ by $SL(3, \mathbb{C})$.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_43b :
    ∃ u v : FreeGroup (Fin 2), ¬ IsConj u v ∧
      ∀ A B : Matrix.SpecialLinearGroup (Fin 3) ℂ,
        Matrix.trace (evalWord u A B).val = Matrix.trace (evalWord v A B).val := by
  sorry

end Kourovka.«18.43»
