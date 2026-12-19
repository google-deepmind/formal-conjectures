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
# Conjecture 2.84

by V. P. Shunkov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 2.84.
-/

@[expose] public section

namespace Kourovka.«2.84»

/--
Suppose that a locally finite group $G$ is a product of two locally nilpotent subgroups. Is $G$
necessarily locally soluble?

A group is locally finite (locally nilpotent, locally soluble) if every finitely generated
subgroup is finite (nilpotent, soluble). The group $G$ is the product of $A$ and $B$ if every
element of $G$ is $ab$ with $a\in A$ and $b\in B$.
-/
@[category research open, question, AMS 20]
theorem kourovka_2_84 :
    ∀ (G : Type) (_ : Group G), (∀ s : Finset G, Finite (Subgroup.closure (s : Set G))) →
      ∀ A B : Subgroup G,
        (∀ s : Finset G, (s : Set G) ⊆ A → Group.IsNilpotent (Subgroup.closure (s : Set G))) →
        (∀ s : Finset G, (s : Set G) ⊆ B → Group.IsNilpotent (Subgroup.closure (s : Set G))) →
        (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
          ∀ s : Finset G, Group.IsSolvable (Subgroup.closure (s : Set G)) := by
  sorry

end Kourovka.«2.84»
