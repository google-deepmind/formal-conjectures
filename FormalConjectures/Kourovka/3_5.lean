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
# Problem 3.5

by N. R. Brumberg

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 3.5.
-/

@[expose] public section

namespace Kourovka.«3.5»

/-- A group is *radicable* (divisible) if every element has an $n$th root for every positive
integer $n$. -/
def IsRadicable (G : Type*) [Group G] : Prop :=
  ∀ g : G, ∀ n : ℕ, 0 < n → ∃ h : G, h ^ n = g

/--
Can a subgroup of a relatively free group be radicable?

The trivial subgroup is always radicable, so the subgroup is required to be nontrivial.
-/
@[category research open, question, AMS 20]
theorem kourovka_3_5 :
    ∃ (F : Type) (_ : Group F), IsRelativelyFree F ∧
      ∃ H : Subgroup F, H ≠ ⊥ ∧ IsRadicable H := by
  sorry

/--
In particular, can a verbal subgroup of a relatively free group be radicable?

As above, the verbal subgroup is required to be nontrivial.
-/
@[category research open, question, AMS 20]
theorem kourovka_3_5.variants.verbal :
    ∃ (F : Type) (_ : Group F), IsRelativelyFree F ∧
      ∃ W : Set (FreeGroup ℕ), verbalSubgroup W F ≠ ⊥ ∧
        IsRadicable (verbalSubgroup W F) := by
  sorry

/-- The trivial group is radicable. -/
@[category test, AMS 20]
theorem isRadicable_bot (G : Type*) [Group G] : IsRadicable (⊥ : Subgroup G) := by
  intro g n _
  refine ⟨1, ?_⟩
  have hg : g = 1 := Subsingleton.elim _ _
  simp [hg]

end Kourovka.«3.5»
