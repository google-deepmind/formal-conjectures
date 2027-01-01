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
# Conjecture 7.55

by N. S. Chernikov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 7.55.
-/

@[expose] public section

namespace Kourovka.«7.55»

/--
Is it true that a group which is a product of two almost abelian subgroups is almost soluble?

A group is almost abelian (almost soluble) if it has an abelian (soluble) subgroup of finite
index. The group $G$ is the product of the subgroups $A$ and $B$ if every element of $G$ is
$ab$ with $a\in A$ and $b\in B$.
-/
@[category research open, question, AMS 20]
theorem kourovka_7_55 :
    ∀ (G : Type) (_ : Group G) (A B : Subgroup G),
      (∃ K : Subgroup G, K ≤ A ∧ K.relIndex A ≠ 0 ∧ ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) →
      (∃ K : Subgroup G, K ≤ B ∧ K.relIndex B ≠ 0 ∧ ∀ x ∈ K, ∀ y ∈ K, x * y = y * x) →
      (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
        ∃ K : Subgroup G, K.FiniteIndex ∧ Group.IsSolvable K := by
  sorry

end Kourovka.«7.55»
