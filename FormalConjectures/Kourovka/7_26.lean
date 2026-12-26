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
# Problem 7.26

by A. V. Kuznetsov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 7.26.
-/

@[expose] public section

namespace Kourovka.«7.26»

open scoped Ordinal

/-- The identities satisfied by every group that satisfies all identities in $W$. It suffices to
consider groups in $\mathrm{Type}$, since the relatively free group on countably many generators
detects every identity. -/
def consequences (W : Set (FreeGroup ℕ)) : Set (FreeGroup ℕ) :=
  {w | ∀ (G : Type) [Group G],
    (∀ v ∈ W, ∀ f : FreeGroup ℕ →* G, f v = 1) →
      ∀ f : FreeGroup ℕ →* G, f w = 1}

/-- A variety of groups, represented by the complete set of identities that hold in it. -/
def Variety := {W : Set (FreeGroup ℕ) // consequences W = W}

/-- The variety $A$ is a subvariety of the variety $B$: every identity of $B$ holds in $A$. -/
def IsSubvariety (A B : Variety) : Prop := B.1 ⊆ A.1

/-- The strict inclusion order on a collection of varieties. -/
def chainOrder (C : Set Variety) (A B : C) : Prop := B.1.1 ⊂ A.1.1

/-- The order types of all chains of proper subvarieties of $V$ that are well-ordered by
inclusion. -/
def chainOrders (V : Variety) : Set Ordinal.{0} :=
  {α | ∃ C : Set Variety,
    (∀ A ∈ C, IsSubvariety A V ∧ A ≠ V) ∧
    (∀ A ∈ C, ∀ B ∈ C, IsSubvariety A B ∨ IsSubvariety B A) ∧
    ∃ h : IsWellOrder C (chainOrder C), α = @Ordinal.type C (chainOrder C) h}

/--
The ordinal height of a variety of groups is the supremum of the order types of all chains of its
proper subvarieties that are well-ordered by inclusion. Is every countable ordinal number the
ordinal height of some variety?

The height is expressed as the least upper bound of these order types. Countable ordinals include
the finite ordinals.
-/
@[category research open, question, AMS 3 20]
theorem kourovka_7_26 :
    ∀ α : Ordinal.{0}, α.card ≤ Cardinal.aleph0 →
      ∃ V : Variety, IsLUB (chainOrders V) α := by
  sorry

/-- Every variety is a subvariety of itself. -/
@[category test, AMS 20]
theorem isSubvariety_refl (V : Variety) : IsSubvariety V V := by
  exact Set.Subset.rfl

end Kourovka.«7.26»
