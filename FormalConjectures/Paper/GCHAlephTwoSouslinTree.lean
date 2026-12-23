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
# GCH and $\aleph_2$-Souslin trees

A tree is a partial order in which the predecessors of each element are well-ordered. Its height is
the least ordinal strictly above the order type of every set of predecessors. A $\kappa$-Souslin tree
is a tree of height $\kappa$ in which every chain and every antichain has size less than $\kappa$.

The generalized continuum hypothesis says that $2^\kappa=\kappa^+$ for every infinite cardinal
$\kappa$. Whether GCH implies the existence of an $\aleph_2$-Souslin tree is open. Jensen proved that
$V=L$ implies the existence of a $\kappa$-Souslin tree for every infinite successor cardinal $\kappa$.
Gregory proved that GCH together with a nonreflecting stationary subset of
$\{\alpha<\aleph_2\mid\operatorname{cf}(\alpha)=\aleph_0\}$ yields an $\aleph_2$-Souslin tree.
Asperó and Golshani proved that a weakly compact cardinal gives a model of GCH with no
$\aleph_2$-Souslin tree.

*References:*
- [Je72] R. B. Jensen, *The fine structure of the constructible hierarchy*, Ann. Math. Logic **4**
  (1972), 229–308.
- [Gr76] J. Gregory, *Higher Souslin trees and the generalized continuum hypothesis*, J. Symbolic
  Logic **41** (1976), 663–671.
- [AG24] D. Asperó and M. Golshani, *The special Aronszajn tree property at $\aleph_2$ and GCH*,
  2024. arXiv:1809.07638.
- [Wikipedia](https://en.wikipedia.org/wiki/Suslin_tree)
-/

@[expose] public section

open Cardinal Ordinal

namespace GCHAlephTwoSouslinTree

/-- The generalized continuum hypothesis: $2^\kappa=\kappa^+$ for every infinite cardinal $\kappa$. -/
def GCH : Prop :=
  ∀ κ : Cardinal.{0}, ℵ₀ ≤ κ → (2 : Cardinal.{0}) ^ κ = Order.succ κ

/-- The strict predecessors of `x`. -/
abbrev Pred {T : Type*} [LT T] (x : T) :=
  {y : T // y < x}

/-- A tree: a partial order in which the strict predecessors of each element are well-ordered. -/
def IsTree (T : Type*) [PartialOrder T] : Prop :=
  ∀ x : T, IsWellOrder (Pred x) (· < ·)

/-- The height of a tree, as the supremum of the successor order types of predecessor sets. -/
noncomputable def treeHeight (T : Type*) [PartialOrder T] (hT : IsTree T) : Ordinal :=
  ⨆ x : T, Order.succ (@Ordinal.type (Pred x) (· < ·) (hT x))

/-- A `κ`-Souslin tree: height `κ`, with every chain and every antichain of size less than `κ`. -/
def IsKappaSouslinTree (κ : Cardinal) (T : Type*) [PartialOrder T] : Prop :=
  ∃ hT : IsTree T,
    treeHeight T hT = κ.ord ∧
      (∀ C : Set T, IsChain (· < ·) C → #C < κ) ∧
        ∀ A : Set T, IsAntichain (· ≤ ·) A → #A < κ

/-- There exists an $\aleph_2$-Souslin tree. -/
def ExistsAlephTwoSouslinTree : Prop :=
  ∃ (T : Type) (_ : PartialOrder T), IsKappaSouslinTree (ℵ_ 2) T

/-- GCH implies $2^{\aleph_0}=\aleph_1$. -/
@[category test, AMS 3]
theorem gch_implies_continuum (h : GCH) : (2 : Cardinal.{0}) ^ ℵ₀ = ℵ₁ := by
  rw [h ℵ₀ le_rfl, succ_aleph0]

/-- The usual order on `ℕ` is a tree. -/
@[category test, AMS 3]
theorem nat_isTree : IsTree ℕ := by
  intro n
  infer_instance

/-- In a linear order, every antichain is a subsingleton. -/
@[category test, AMS 3]
theorem linearOrder_antichain_subsingleton {T : Type*} [LinearOrder T] {A : Set T}
    (hA : IsAntichain (· ≤ ·) A) : A.Subsingleton := by
  intro x hx y hy
  by_contra hne
  rcases le_total x y with h | h
  · exact hA hx hy hne h
  · exact hA hy hx (Ne.symm hne) h

/-- Every subset of `ℕ` is a chain. -/
@[category test, AMS 3]
theorem nat_chain (C : Set ℕ) : IsChain (· < ·) C := by
  intro x _ y _ hne
  exact lt_or_gt_of_ne hne

/-- The empty set is an antichain. -/
@[category test, AMS 3]
theorem empty_antichain {T : Type*} [PartialOrder T] : IsAntichain (· ≤ ·) (∅ : Set T) :=
  IsAntichain.empty

/--
Does the generalized continuum hypothesis imply the existence of an $\aleph_2$-Souslin tree?
-/
@[category research open, question, AMS 3]
theorem gch_implies_aleph_two_souslin_tree : GCH → ExistsAlephTwoSouslinTree := by
  sorry

end GCHAlephTwoSouslinTree
