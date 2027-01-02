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
# Problem 10.78

by V. P. Shunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 10.78.
-/

@[expose] public section

namespace Kourovka.«10.78»

open scoped Pointwise

/--
Does there exist a group that is not a Chernikov group but is the product of two Chernikov
subgroups?

Here the product means that every element of $G$ is a product $ab$ with $a \in A$ and $b \in B$.
-/
@[category research open, question, AMS 20]
theorem kourovka_10_78 :
    ∃ (G : Type) (_ : Group G) (A B : Subgroup G),
      IsChernikov A ∧ IsChernikov B ∧
      (A : Set G) * (B : Set G) = Set.univ ∧ ¬ IsChernikov G := by
  sorry

end Kourovka.«10.78»
