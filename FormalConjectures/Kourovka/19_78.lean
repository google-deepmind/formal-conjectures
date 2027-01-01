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
# Conjecture 19.78

by J.-P. Serre

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 19.78.
-/

@[expose] public section

namespace Kourovka.«19.78»

/--
Does there exist an infinite simple subgroup of $SL(2,{\mathbb{Q}})$?

This is a special case of a question which Serge Cantat asked me about “non-algebraic” simple
subgroups of $GL(n,{\mathbb{C}})$. It is also a special case of 15.57.
-/
@[category research open, question, AMS 20]
theorem kourovka_19_78 :
    ∃ H : Subgroup (Matrix.SpecialLinearGroup (Fin 2) ℚ), Infinite H ∧ IsSimpleGroup H := by
  sorry

end Kourovka.«19.78»
