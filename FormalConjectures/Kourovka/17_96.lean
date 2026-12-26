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
# Problem 17.96

by P. M. Neumann

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.96.
-/

@[expose] public section

namespace Kourovka.«17.96»

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/--
A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables.
-/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/-- The class $W$ is contained in the class $V$. -/
def IsSubclass (W V : GroupClass) : Prop :=
  ∀ (G : Type) [Group G], W G → V G

/-- The class $W$ is properly contained in the class $V$. -/
def IsProperSubclass (W V : GroupClass) : Prop :=
  IsSubclass W V ∧ ∃ (G : Type) (_ : Group G), V G ∧ ¬ W G

/--
Does there exist a variety of groups $\mathcal{V}$ which contains only countably many
subvarieties, but in which there is an infinite properly descending chain of subvarieties
$\mathcal{W}_0 \supsetneq \mathcal{W}_1 \supsetneq \mathcal{W}_2 \supsetneq \cdots$?
-/
@[category research open, question, AMS 20]
theorem kourovka_17_96 :
    ∃ V : GroupClass, IsVariety V ∧
      {W : GroupClass | IsVariety W ∧ IsSubclass W V}.Countable ∧
      ∃ W : ℕ → GroupClass, (∀ i, IsVariety (W i) ∧ IsSubclass (W i) V) ∧
        ∀ i, IsProperSubclass (W (i + 1)) (W i) := by
  sorry

/-- The class of all groups is a variety. -/
@[category test, AMS 20]
theorem isVariety_all : IsVariety (fun _ _ => True) := by
  exact ⟨∅, by simp⟩

end Kourovka.«17.96»
