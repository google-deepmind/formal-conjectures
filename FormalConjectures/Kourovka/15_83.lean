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
# Conjecture 15.83

by Yu. V. Sosnovskiĭ

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.83.
-/

@[expose] public section

namespace Kourovka.«15.83»

/-- The matrix $\left(\begin{array}{cc}1&\alpha\\ 0&1\end{array}\right)$ in $SL_2(\mathbb{Q})$. -/
def upper (α : ℚ) : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1, α; 0, 1], by simp⟩

/-- The matrix $\left(\begin{array}{cc}1&0\\ \alpha&1\end{array}\right)$ in $SL_2(\mathbb{Q})$. -/
def lower (α : ℚ) : Matrix.SpecialLinearGroup (Fin 2) ℚ :=
  ⟨!![1, 0; α, 1], by simp⟩

/--
(Yu. I. Merzlyakov). Does there exist a rational number $\alpha$ such that $|\alpha|<2$ and the
matrices $\left(\begin{array}{cc}1&\alpha\\ 0&1\end{array}\right)$ and
$\left(\begin{array}{cc}1&0\\ \alpha&1\end{array}\right)$ generate a free group?

"Generate a free group" is read as "freely generate a free group of rank $2$": the homomorphism
from the free group on two generators that sends them to the two matrices is injective. For
$\alpha \neq 0$ the two matrices do not commute, so if the group they generate is free, it has
rank $2$; free groups of finite rank are Hopfian, so the two matrices are then a free basis. For
$\alpha = 0$ both matrices are the identity, and they generate the trivial group.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_83 :
    ∃ α : ℚ, |α| < 2 ∧ Function.Injective (FreeGroup.lift ![upper α, lower α]) := by
  sorry

end Kourovka.«15.83»
