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
# Problem 4.48

by A. Yu. Olshanskii

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 4.48.
-/

@[expose] public section

namespace Kourovka.«4.48»

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/-- A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables. -/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/-- An $A$-group is a locally finite group all of whose Sylow subgroups are abelian.
Sylow $p$-subgroups are maximal $p$-subgroups. -/
def IsAGroup (G : Type*) [Group G] : Prop :=
  (∀ S : Set G, S.Finite → Finite (Subgroup.closure S)) ∧
    ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, IsMulCommutative (P : Subgroup G)

/--
Does every variety of $A$-groups possess a finite basis of identities?
-/
@[category research open, question, AMS 20]
theorem kourovka_4_48 :
    ∀ V : GroupClass, IsVariety V →
      (∀ (G : Type) [Group G], V G → IsAGroup G) →
      ∃ W : Finset (FreeGroup ℕ), ∀ (G : Type) [Group G],
        V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1 := by
  sorry

/-- Every finite abelian group is an $A$-group. -/
@[category test, AMS 20]
theorem isAGroup_of_finite_commGroup (G : Type*) [CommGroup G] [Finite G] : IsAGroup G := by
  refine ⟨fun _ _ => inferInstance, ?_⟩
  intro p _ P
  infer_instance

end Kourovka.«4.48»
