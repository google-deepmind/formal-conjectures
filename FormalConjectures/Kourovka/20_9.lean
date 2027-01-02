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
# Conjecture 20.9

by G. M. Bergman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 20.9.
-/

@[expose] public section

namespace Kourovka.«20.9»

/--
In the group algebra of a free group over a field, does every element whose support in the group has
cardinality more than 1 generate a proper 2-sided ideal? This question is one of several related
questions in (G. M. Bergman, Commun. Algebra, 49, no. 9 (2021), 3760–3776).
-/
@[category research open, question, AMS 16 20]
theorem kourovka_20_9 :
    ∀ (K : Type) (_ : Field K) (X : Type) (a : MonoidAlgebra K (FreeGroup X)),
      1 < a.coeff.support.card → TwoSidedIdeal.span {a} ≠ ⊤ := by
  sorry

end Kourovka.«20.9»
