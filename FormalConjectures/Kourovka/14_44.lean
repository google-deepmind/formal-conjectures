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
# Conjecture 14.44

by L. S. Kazarin, J. Sangroniz

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v51), Problem 14.44.

- [Ga70] P. X. Gallagher, *The number of conjugacy classes in a finite group*,
  Math. Z., 118 (1970), 175–179.
- [Re08] C. Reid, *A problem in the Kourovka notebook concerning the number of conjugacy classes
  of a finite group*, [arXiv:0810.5494](https://arxiv.org/abs/0810.5494).
-/

@[expose] public section

open scoped Pointwise

namespace Kourovka.«14.44»

/--
Let $k(X)$ denote the number of conjugacy classes of a finite group $X$. Suppose that a finite
group $G=AB$ is a product of two subgroups $A,B$ of coprime orders. Is it true that
$k(AB)\leqslant k(A)k(B)$? Note that one cannot drop the coprimeness condition and the answer is
positive if one of the subgroups is normal, see Archive, 11.43.

The hypothesis `(A : Set G) * (B : Set G) = Set.univ` says that $G = AB$: every element of $G$ is
a product $ab$ with $a \in A$ and $b \in B$.

Problem 11.43 of the Archive gives an example without the coprimeness condition: the dihedral
group of order $60$ is a product of dihedral subgroups of orders $6$ and $10$, and it has $18$
conjugacy classes, while the subgroups have $3$ and $4$. It also says that the case of a normal
subgroup follows from [Ga70]. A minimal soluble counterexample to the problem has Fitting height
at least $3$ and order at least $2000$ [Re08].
-/
@[category research open, question, AMS 20]
theorem kourovka_14_44 :
    ∀ (G : Type) (_ : Group G), Finite G → ∀ A B : Subgroup G,
      (A : Set G) * (B : Set G) = Set.univ → (Nat.card A).Coprime (Nat.card B) →
      Nat.card (ConjClasses G) ≤ Nat.card (ConjClasses A) * Nat.card (ConjClasses B) := by
  sorry

end Kourovka.«14.44»
