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

public import FormalConjecturesForMathlib.Combinatorics.Tanglegram
public import Mathlib.Data.Fintype.Prod

/-!
# Tanglegram layouts and crossing numbers

Every layout of a rooted tree orders its leaves so that each cluster occupies an interval.
Conversely, such a leaf order can be realized by ordering the children of each internal vertex.
A layout of a tanglegram uses such an order for each tree. Two matching edges cross if their
labels are in opposite orders on the left and right sides.

* [Anderson et al., *Analogies between the crossing number and the tangle crossing
  number*](https://arxiv.org/abs/1709.08119), §2.
-/

@[expose] public section

namespace RootedPhylogeneticTree

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A leaf order of a rooted phylogenetic tree is compatible when each cluster occupies an
interval of the order. The bijection assigns a position to every leaf. -/
def IsCompatibleLeafOrder (T : RootedPhylogeneticTree (Finset.univ : Finset α))
    (order : α ≃ Fin (Fintype.card α)) : Prop :=
  ∀ C ∈ T.clusters, ∀ a b c, a ∈ C → c ∈ C →
    order a ≤ order b → order b ≤ order c → b ∈ C

end RootedPhylogeneticTree

namespace Tanglegram

variable {α : Type*} [Fintype α] [DecidableEq α]

/-- A layout of a tanglegram consists of compatible leaf orders on both trees. -/
structure Layout (T : Tanglegram α) where
  leftOrder : α ≃ Fin (Fintype.card α)
  rightOrder : α ≃ Fin (Fintype.card α)
  left_compatible : T.left.IsCompatibleLeafOrder leftOrder
  right_compatible : T.right.IsCompatibleLeafOrder rightOrder

variable {T : Tanglegram α}

/-- The number of crossing pairs in a layout. Each pair is counted once by requiring its
first label to precede its second label in the left leaf order. -/
def Layout.crossingCount (L : T.Layout) : ℕ :=
  (Finset.univ.filter fun p : α × α ↦
    L.leftOrder p.1 < L.leftOrder p.2 ∧ L.rightOrder p.2 < L.rightOrder p.1).card

/-- A layout with the same leaf order on both sides has no crossings. -/
theorem Layout.crossingCount_eq_zero_of_sameOrder (L : T.Layout)
    (h : L.leftOrder = L.rightOrder) : L.crossingCount = 0 := by
  unfold crossingCount
  rw [h]
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro p _ hp
  exact (not_lt_of_ge hp.2.le) hp.1

end Tanglegram
