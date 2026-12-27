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
# Problem 11.114

by N. S. Chernikov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.114.
-/

@[expose] public section

namespace Kourovka.«11.114»

open scoped commutatorElement

/-- A group is *hyperabelian* if it has an ascending series of normal subgroups from $1$ to $G$
with abelian factors. At limit ordinals the series is the union of the preceding terms. -/
def IsHyperabelian (G : Type) [Group G] : Prop :=
  ∃ (α : Ordinal.{0}) (S : Ordinal.{0} → Subgroup G),
    S 0 = ⊥ ∧ S α = ⊤ ∧ Monotone S ∧
    (∀ β ≤ α, (S β).Normal) ∧
    (∀ β < α, ⁅S (Order.succ β), S (Order.succ β)⁆ ≤ S β) ∧
    (∀ β ≤ α, Order.IsSuccLimit β → S β = ⨆ (γ : Ordinal.{0}) (_ : γ < β), S γ)

/--
Is every locally graded group of finite special rank almost hyperabelian, that is, does it have a
hyperabelian subgroup of finite index?

This is true in the class of periodic locally graded groups (Ukrain. Math. J., 42, no. 7 (1990),
855–861).
-/
@[category research open, question, AMS 20]
theorem kourovka_11_114 :
    ∀ (G : Type) [Group G], IsLocallyGraded G → HasFiniteSpecialRank G →
      ∃ H : Subgroup G, H.FiniteIndex ∧ IsHyperabelian H := by
  sorry

/-- Every finite group is locally graded. -/
@[category test, AMS 20]
theorem isLocallyGraded_of_finite (G : Type*) [Group G] [Finite G] :
    IsLocallyGraded G := by
  intro H _ hH
  refine ⟨⊥, inferInstance, inferInstance, ?_⟩
  intro h
  apply hH
  rw [eq_bot_iff]
  intro x hx
  have : (⟨x, hx⟩ : H) ∈ (⊥ : Subgroup H) := by rw [h]; trivial
  simpa using congrArg Subtype.val (Subgroup.mem_bot.mp this)

end Kourovka.«11.114»
