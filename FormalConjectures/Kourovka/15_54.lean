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
# Problem 15.54

by V. D. Mazurov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.54.
-/

@[expose] public section

namespace Kourovka.«15.54»

/-- A group is *locally cyclic* if every finitely generated subgroup is cyclic. -/
def IsLocallyCyclic (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → IsCyclic H

/-- The set of elements of odd order that are inverted by conjugation with $i$. -/
def invertedOdd {G : Type*} [Group G] (i : G) : Set G :=
  {x | Odd (orderOf x) ∧ i⁻¹ * x * i = x⁻¹}

/--
Suppose that $G$ is a periodic group containing an involution $i$ such that the centralizer
$C_G(i)$ is a locally cyclic $2$-group. Does the set of all elements of odd order in $G$ that are
inverted by $i$ form a subgroup?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_54 :
    ∀ (G : Type) [Group G], (∀ g : G, IsOfFinOrder g) →
      ∀ i : G, orderOf i = 2 →
        IsLocallyCyclic (Subgroup.centralizer ({i} : Set G)) →
        IsPGroup 2 (Subgroup.centralizer ({i} : Set G)) →
        ∃ H : Subgroup G, (H : Set G) = invertedOdd i := by
  sorry

/-- The identity is an element of odd order inverted by every element. -/
@[category test, AMS 20]
theorem one_mem_invertedOdd {G : Type*} [Group G] (i : G) : (1 : G) ∈ invertedOdd i := by
  simp [invertedOdd]

end Kourovka.«15.54»
