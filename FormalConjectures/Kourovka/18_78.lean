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
# Problem 18.78

by D. S. Passman

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.78.
-/

@[expose] public section

namespace Kourovka.«18.78»

/--
A $K$-algebra $A$ is a twisted group algebra of $G$ over $K$ if it has a $K$-basis
$(b_g)_{g \in G}$ such that $b_g b_h = c \, b_{gh}$ for some nonzero scalar $c \in K$, depending
on $g$ and $h$.
-/
def IsTwistedGroupAlgebra (K G A : Type*) [Field K] [Group G] [Ring A] [Algebra K A] : Prop :=
  ∃ b : Module.Basis G K A, ∀ g h : G, ∃ c : Kˣ, b g * b h = (c : K) • b (g * h)

/--
Let $K^t G$ be a twisted group algebra of the finite group $G$ over the field $K$. If $K^t G$ is
a simple $K$-algebra, is $G$ necessarily solvable?

This is known to be true if $K^t G$ is central simple. Every two-sided ring ideal of a unital
$K$-algebra is a $K$-subspace, so simplicity as a $K$-algebra is equivalent to `IsSimpleRing`.
-/
@[category research open, question, AMS 16 20]
theorem kourovka_18_78 :
    ∀ (K : Type) (_ : Field K) (G : Type) (_ : Group G) (_ : Finite G)
      (A : Type) (_ : Ring A) (_ : Algebra K A),
      IsTwistedGroupAlgebra K G A → IsSimpleRing A → Group.IsSolvable G := by
  sorry

end Kourovka.«18.78»
