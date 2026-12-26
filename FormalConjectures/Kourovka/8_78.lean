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
# Problem 8.78

by B. Hartley

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 8.78.
-/

@[expose] public section

namespace Kourovka.«8.78»

/-- A group is locally soluble if every finitely generated subgroup is soluble. -/
def IsLocallySolubleGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Group.IsSolvable (Subgroup.closure S)

/-- A group is locally nilpotent if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotentGroup (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Group.IsNilpotent (Subgroup.closure S)

/--
Does there exist a countable periodic locally soluble group that contains a copy of every
countable periodic locally soluble group?
-/
@[category research open, question, AMS 20]
theorem kourovka_8_78 :
    ∃ (U : Type) (_ : Group U), Countable U ∧ (∀ u : U, IsOfFinOrder u) ∧
      IsLocallySolubleGroup U ∧
      ∀ (G : Type) (_ : Group G), Countable G → (∀ g : G, IsOfFinOrder g) →
        IsLocallySolubleGroup G → ∃ φ : G →* U, Function.Injective φ := by
  sorry

/--
Does there exist a countable periodic locally nilpotent group that contains a copy of every
countable periodic locally nilpotent group?
-/
@[category research open, question, AMS 20]
theorem kourovka_8_78.variants.locallyNilpotent :
    ∃ (U : Type) (_ : Group U), Countable U ∧ (∀ u : U, IsOfFinOrder u) ∧
      IsLocallyNilpotentGroup U ∧
      ∀ (G : Type) (_ : Group G), Countable G → (∀ g : G, IsOfFinOrder g) →
        IsLocallyNilpotentGroup G → ∃ φ : G →* U, Function.Injective φ := by
  sorry

/-- Every finite group is locally soluble. -/
@[category test, AMS 20]
theorem isLocallySolubleGroup_of_isSolvable (G : Type*) [Group G] [Group.IsSolvable G] :
    IsLocallySolubleGroup G := by
  intro S _
  infer_instance

end Kourovka.«8.78»
