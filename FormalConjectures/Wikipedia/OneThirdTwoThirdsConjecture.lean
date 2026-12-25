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
# OneThirdTwoThirdsConjecture

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/1/3%E2%80%932/3_conjecture)
-/

@[expose] public section

namespace OneThirdTwoThirdsConjecture

/-- A finite partial order is total when every two elements are comparable. -/
def IsTotalPoset (α : Type*) [LE α] : Prop :=
  ∀ x y : α, x ≤ y ∨ y ≤ x

/-- The linear extensions of a finite partial order `α`, represented as injective order-preserving
maps from `Fin (Fintype.card α)` to `α`. -/
def linearExtensions (α : Type*) [Fintype α] [PartialOrder α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] :
    Finset (Fin (Fintype.card α) → α) :=
  Finset.univ.filter (fun e =>
    (∀ i j, e i = e j → i = j) ∧
    (∀ i j, e i ≤ e j → i ≤ j))

/-- The number of linear extensions in which `x` occurs before `y`. -/
def beforeCount (α : Type*) [Fintype α] [PartialOrder α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)] (x y : α) : ℕ :=
  ((linearExtensions α).filter (fun e =>
    ∃ i j : Fin (Fintype.card α), e i = x ∧ e j = y ∧ i < j)).card

/-- The proportion `count / total` lies between `1/3` and `2/3`, inclusive. -/
def betweenOneThirdTwoThirds (total count : ℕ) : Prop :=
  total ≤ 3 * count ∧ 3 * count ≤ 2 * total

/-- A two-element antichain, used for sanity checks. -/
inductive TwoAntichain where
  | a
  | b
  deriving DecidableEq

instance : Fintype TwoAntichain where
  elems := {TwoAntichain.a, TwoAntichain.b}
  complete := by
    intro x
    cases x <;> simp

instance : PartialOrder TwoAntichain where
  le x y := x = y
  lt _ _ := False
  le_refl x := rfl
  le_trans _ _ _ h₁ h₂ := h₁.trans h₂
  lt_iff_le_not_ge x y := by
    cases x <;> cases y <;> simp
  le_antisymm _ _ h _ := h

instance : DecidableRel (· ≤ · : TwoAntichain → TwoAntichain → Prop) :=
  fun x y => inferInstanceAs (Decidable (x = y))

@[category test, AMS 6]
theorem fin_two_linear_extensions :
    IsTotalPoset (Fin 2) ∧
      (linearExtensions (Fin 2)).card = 1 ∧
      beforeCount (Fin 2) 0 1 = 1 := by
  unfold IsTotalPoset linearExtensions beforeCount
  decide

@[category test, AMS 6]
theorem twoAntichain_linear_extensions :
    ¬ IsTotalPoset TwoAntichain ∧
      (linearExtensions TwoAntichain).card = 2 ∧
      beforeCount TwoAntichain TwoAntichain.a TwoAntichain.b = 1 := by
  unfold IsTotalPoset linearExtensions beforeCount
  decide

@[category test, AMS 6]
theorem betweenOneThirdTwoThirds_three_one :
    betweenOneThirdTwoThirds 3 1 := by
  unfold betweenOneThirdTwoThirds
  decide

/--
In every finite partially ordered set that is not a total order, there exist two distinct elements
`x` and `y` such that the proportion of linear extensions in which `x` precedes `y` is between
$1/3$ and $2/3$, inclusive.
-/
@[category research open, AMS 6]
theorem one_third_two_thirds_conjecture
    (α : Type*) [Fintype α] [PartialOrder α] [DecidableEq α]
    [DecidableRel (· ≤ · : α → α → Prop)]
    (hnot : ¬ IsTotalPoset α) :
    ∃ x y : α, x ≠ y ∧
      betweenOneThirdTwoThirds (linearExtensions α).card (beforeCount α x y) := by
  sorry

end OneThirdTwoThirdsConjecture
