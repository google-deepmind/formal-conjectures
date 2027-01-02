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
# Problem 15.84

by Yu. V. Sosnovskiĭ

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.84.
- Yu. I. Merzlyakov, Sov. Math. Dokl., 19 (1978), 64–68.
-/

@[expose] public section

namespace Kourovka.«15.84»

/-- The three matrices
$\left(\begin{array}{cc}1&\alpha\\ 0&1\end{array}\right)$,
$\left(\begin{array}{cc}1&0\\ \beta&1\end{array}\right)$ and
$\left(\begin{array}{cc}1-\gamma&-\gamma\\ \gamma&1+\gamma\end{array}\right)$
in $SL_2(\mathbb{Q})$. -/
def matrices (α β γ : ℚ) : Fin 3 → Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ![⟨!![1, α; 0, 1], by simp⟩,
    ⟨!![1, 0; β, 1], by simp⟩,
    ⟨!![1 - γ, -γ; γ, 1 + γ], by simp [Matrix.det_fin_two]; ring⟩]

/--
Are there rational numbers $\alpha$, $\beta$, $\gamma$, each less than $3$ in absolute value,
such that the three matrices defined above generate a free group of rank three?

As in Problem 15.83, this is read as the three matrices freely generating a free group: the
homomorphism from the free group on three generators sending the generators to these matrices is
injective.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_84 :
    ∃ α β γ : ℚ, |α| < 3 ∧ |β| < 3 ∧ |γ| < 3 ∧
      Function.Injective (FreeGroup.lift (matrices α β γ)) := by
  sorry

/-- When all three parameters vanish, all three matrices are the identity. -/
@[category test, AMS 20]
theorem matrices_zero (j : Fin 3) : matrices 0 0 0 j = 1 := by
  fin_cases j <;> ext a b <;> fin_cases a <;> fin_cases b <;> simp [matrices]

end Kourovka.«15.84»
