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
# Problem 18.70

by A. Minasyan

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.70.
-/


@[expose] public section

namespace Kourovka.«18.70»

/--
A group $W$ is *conjugacy separable* if any two elements that are not conjugate in $W$ have
non-conjugate images in some finite quotient of $W$.
-/
def IsConjugacySeparable (W : Type*) [Group W] : Prop :=
  ∀ x y : W, ¬ IsConj x y →
    ∃ (Q : Type) (_ : Group Q) (_ : Finite Q) (f : W →* Q),
      Function.Surjective f ∧ ¬ IsConj (f x) (f y)

/--
Is every finitely generated Coxeter group conjugacy separable?

Some special cases were considered in (P.-E. Caprace, A. Minasyan, Illinois J. Math., 57, no. 2
(2013), 499--523). A group is a Coxeter group if it admits a Coxeter system for some Coxeter
matrix.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_70 :
    ∀ (W : Type) (_ : Group W), Group.FG W → IsCoxeterGroup W → IsConjugacySeparable W := by
  sorry

end Kourovka.«18.70»
