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
# Conjecture 15.51

by V. D. Mazurov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.51.
-/

@[expose] public section

namespace Kourovka.«15.51»

open scoped commutatorElement

/--
Suppose that $G$ is a periodic group satisfying the identity $[x,y]^{5}=1$. Is then the derived
subgroup $[G,G]$ a $5$-group?

A group is periodic if every element has finite order, and it is a $5$-group if the order of
every element is a power of $5$. The identity does not depend on the convention for commutators,
because $x^{-1}y^{-1}xy$ is the commutator $aba^{-1}b^{-1}$ of $a = x^{-1}$ and $b = y^{-1}$.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_51 :
    ∀ (G : Type) (_ : Group G), IsMulTorsion G → (∀ x y : G, ⁅x, y⁆ ^ 5 = 1) →
      IsPGroup 5 (commutator G) := by
  sorry

end Kourovka.«15.51»
