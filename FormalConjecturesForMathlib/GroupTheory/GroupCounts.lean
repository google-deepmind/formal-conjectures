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

public import Mathlib.Algebra.Category.Grp.FiniteGrp
public import Mathlib.CategoryTheory.IsomorphismClasses
public import Mathlib.Data.Set.Card

/-!
# Number of groups of a given order

The number of finite groups of a given order up to isomorphism.

*References:*
* [EP1160] *Erdős Problem 1160*. [erdosproblems.com](https://www.erdosproblems.com/1160)
* [Kourovka] E. I. Khukhro and V. D. Mazurov (eds.), *The Kourovka Notebook*, Problem 15.99.
  [arXiv:1401.0300](https://arxiv.org/abs/1401.0300v52)
-/

@[expose] public section

namespace Group

/-- The number of groups of order $n$ up to isomorphism: the number of isomorphism
classes of finite groups $G$ with $\lvert G\rvert = n$.

The groups are the objects of `FiniteGrp.{0}`, the category of finite groups in the lowest
universe. Every finite group is isomorphic to one of them. Two objects are in the same class if
`Nonempty (G ≅ H)` (`CategoryTheory.isIsomorphicSetoid`). We take the image of
`{G | Nat.card G = n}` in the quotient by this relation and count it with `Set.ncard`.

For $n\geq 1$ the number of classes is finite, because a group of order $n$ is determined up to
isomorphism by a multiplication table on `Fin n`. So `Set.ncard` is the true count and not the
junk value $0$ of an infinite set. For $n=0$ the set is empty (a group has an identity), so
$\operatorname{numGroups}(0)=0$. -/
noncomputable def numGroups (n : ℕ) : ℕ :=
  (Quotient.mk (CategoryTheory.isIsomorphicSetoid FiniteGrp.{0}) ''
    {G : FiniteGrp.{0} | Nat.card G = n}).ncard

end Group
