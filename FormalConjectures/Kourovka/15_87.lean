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
# Problem 15.87

by N. M. Suchkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.87.
-/

@[expose] public section

namespace Kourovka.«15.87»

/--
Suppose that a $2$-group $G$ admits a regular periodic locally cyclic group of automorphisms that
transitively permutes the set of involutions of $G$. Is $G$ locally finite?

The group of automorphisms is a subgroup $A$ of $\operatorname{Aut}(G)$. It is regular if every
non-identity element of $A$ fixes only the identity of $G$. It is periodic if every element has
finite order, and locally cyclic if every finitely generated subgroup is cyclic. An involution is
an element of order $2$. A group is locally finite if every finitely generated subgroup is finite.
-/
@[category research open, question, AMS 20]
theorem kourovka_15_87 :
    ∀ (G : Type) [Group G], IsPGroup 2 G →
      ∀ A : Subgroup (MulAut G),
        (∀ a ∈ A, a ≠ 1 → MonoidHom.FixedPointFree a) →
        IsMulTorsion A →
        (∀ H : Subgroup A, H.FG → IsCyclic H) →
        (∀ x y : G, orderOf x = 2 → orderOf y = 2 → ∃ a ∈ A, a x = y) →
        ∀ H : Subgroup G, H.FG → Finite H := by
  sorry

/-- A regular group of automorphisms maps every involution to an involution. -/
@[category test, AMS 20]
theorem orderOf_aut_involution {G : Type*} [Group G] (a : MulAut G) {x : G}
    (hx : orderOf x = 2) : orderOf (a x) = 2 := by
  exact (orderOf_injective a.toMonoidHom a.injective x).trans hx

end Kourovka.«15.87»
