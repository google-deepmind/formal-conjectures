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
# Kourovka Problem 17.123

by W. J. Shi

Do there exist finite groups `G₁`, `G₂` such that `π_e(G₁) = π_e(G₂)`, `h(π_e(G₁)) < ∞`,
and each non-abelian composition factor of each of the groups `G₁`, `G₂` is not isomorphic
to a section of the other?

Here `π_e(G)` is the set of orders of elements of `G`, and `h(Γ)` is the number of
non-isomorphic finite groups `G` with `π_e(G) = Γ`.

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300), Problem 17.123.
-/

@[expose] public section

namespace Kourovka.«17.123»

/-- A finite group, bundled with its group structure. -/
structure FiniteGrp where
  carrier : Type
  group : Group carrier
  finite : Finite carrier

attribute [instance] FiniteGrp.group FiniteGrp.finite

/-- Two bundled finite groups are isomorphic. -/
def Iso (G H : FiniteGrp) : Prop :=
  Nonempty (G.carrier ≃* H.carrier)

/-- Orders of elements of a finite group. -/
def elementOrders (G : FiniteGrp) : Set ℕ :=
  {n | ∃ g : G.carrier, orderOf g = n}

/-- There are only finitely many isomorphism classes of finite groups with the same element orders as `G`. -/
def FinitelyManyWithSameOrders (G : FiniteGrp) : Prop :=
  ∃ reps : Finset FiniteGrp,
    (∀ H : FiniteGrp, elementOrders H = elementOrders G →
      ∃ R ∈ reps, Iso H R) ∧
    (∀ R ∈ reps, elementOrders R = elementOrders G)

/-- `L` is a section of `G`: a quotient of a subgroup of `G`. -/
def IsSection (L G : FiniteGrp) : Prop :=
  ∃ H : Subgroup G.carrier, ∃ N : Subgroup H, ∃ _ : N.Normal,
    Nonempty (L.carrier ≃* H ⧸ N)

/-- `L` is isomorphic to a composition factor of `G` if it is a simple section. -/
def IsCompositionFactor (L G : FiniteGrp) : Prop :=
  IsSimpleGroup L.carrier ∧ IsSection L G

/-- Every non-abelian composition factor of `G` fails to be isomorphic to a section of `H`. -/
def NonabelianFactorsAvoidSections (G H : FiniteGrp) : Prop :=
  ∀ L : FiniteGrp, IsCompositionFactor L G → ¬ IsMulCommutative L.carrier → ¬ IsSection L H

/--
**Kourovka 17.123.**

Do there exist finite groups with the same element orders, only finitely many finite groups
with those element orders, and with no non-abelian composition factor of either isomorphic
to a section of the other?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_123 :
    ∃ G₁ G₂ : FiniteGrp,
      elementOrders G₁ = elementOrders G₂ ∧
      FinitelyManyWithSameOrders G₁ ∧
      NonabelianFactorsAvoidSections G₁ G₂ ∧
      NonabelianFactorsAvoidSections G₂ G₁ := by
  sorry

/-- Isomorphism of bundled finite groups is reflexive. -/
@[category test, AMS 20]
theorem iso_refl (G : FiniteGrp) : Iso G G :=
  ⟨MulEquiv.refl _⟩

/-- The identity has order 1. -/
@[category test, AMS 20]
theorem order_one (G : FiniteGrp) : (1 : ℕ) ∈ elementOrders G := by
  exact ⟨1, orderOf_one⟩

/-- Every finite group is a section of itself. -/
@[category test, AMS 20]
theorem bot_normal_top (G : FiniteGrp) :
    (⊥ : Subgroup (⊤ : Subgroup G.carrier)).Normal :=
  inferInstance

end Kourovka.«17.123»
