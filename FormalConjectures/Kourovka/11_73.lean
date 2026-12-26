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
# Problem 11.73

by A. Yu. Olshanskii

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 11.73.
-/

@[expose] public section

namespace Kourovka.«11.73»

/-- A group is relatively free if it has a generating set $X$ such that every map from $X$ into
the group extends to an endomorphism. Equivalently, it is a free group in the variety it
generates. -/
def IsRelativelyFree (G : Type*) [Group G] : Prop :=
  ∃ X : Set G, Subgroup.closure X = ⊤ ∧
    ∀ f : X → G, ∃ φ : G →* G, ∀ x : X, φ x = f x

/--
Is every finitely presented relatively free group virtually nilpotent?
That is, does it contain a nilpotent subgroup of finite index?
-/
@[category research open, question, AMS 20]
theorem kourovka_11_73 :
    ∀ (G : Type) [Group G], IsRelativelyFree G → Group.IsFinitelyPresented G →
      ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsNilpotent H := by
  sorry

/-- Every absolutely free group is relatively free. -/
@[category test, AMS 20]
theorem isRelativelyFree_freeGroup (α : Type*) : IsRelativelyFree (FreeGroup α) := by
  classical
  refine ⟨Set.range FreeGroup.of, FreeGroup.closure_range_of α, ?_⟩
  intro f
  refine ⟨FreeGroup.lift (fun a => f ⟨FreeGroup.of a, ⟨a, rfl⟩⟩), ?_⟩
  rintro ⟨_, a, rfl⟩
  exact FreeGroup.lift_apply_of

end Kourovka.«11.73»
