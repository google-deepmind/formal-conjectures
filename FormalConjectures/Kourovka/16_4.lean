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
# Conjecture 16.4

by Z. Arad

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.4.

- [BFM24] A. Beltrán, M. J. Felipe and C. Melchor, *Some problems about products of conjugacy
  classes in finite groups*, [arXiv:2402.08131](https://arxiv.org/abs/2402.08131) (2024).
-/

@[expose] public section

namespace Kourovka.«16.4»

open Pointwise

/--
Let $G$ be a finite group with $C,D$ two nontrivial conjugacy classes such that $CD$ is also a
conjugacy class. Can $G$ be a non-abelian simple group?

A conjugacy class is nontrivial if it is not the class of the identity element. The hypothesis
`∃ x y : G, x * y ≠ y * x` says that $G$ is non-abelian.

Arad and Herzog conjectured that the answer is "no". See [BFM24] for a survey of results on
products of conjugacy classes.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_4 :
    ∃ (G : Type) (_ : Group G), Finite G ∧ IsSimpleGroup G ∧ (∃ x y : G, x * y ≠ y * x) ∧
      ∃ C D E : ConjClasses G, C ≠ ConjClasses.mk 1 ∧ D ≠ ConjClasses.mk 1 ∧
        C.carrier * D.carrier = E.carrier := by
  sorry

end Kourovka.«16.4»
