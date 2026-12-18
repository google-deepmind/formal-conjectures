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
# Conjecture 13.53

by A. I. Sozutov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.53.
-/

@[expose] public section

namespace Kourovka.«13.53»

/--
Let $a,\,b$ be elements of finite order of the infinite group $G=\left<a,\,b\right>$. Is it true
that there are infinitely many elements $g\in G$ such that the subgroup $\left<a,\,b^{g}\right>$
is infinite?

Here $b^{g} = g^{-1}bg$. Since $g$ runs over all of $G$, the other convention $gbg^{-1}$ gives
the same question.
-/
@[category research open, question, AMS 20]
theorem kourovka_13_53 :
    ∀ (G : Type) (_ : Group G), Infinite G → ∀ a b : G, IsOfFinOrder a → IsOfFinOrder b →
      Subgroup.closure {a, b} = ⊤ →
        {g : G | Infinite (Subgroup.closure {a, g⁻¹ * b * g})}.Infinite := by
  sorry

end Kourovka.«13.53»
