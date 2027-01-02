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
# Problem 9.77

by V. P. Shunkov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 9.77.
-/

@[expose] public section

namespace Kourovka.«9.77»

/-- A group is binary finite if every two of its elements generate a finite subgroup. -/
def IsBinaryFinite (G : Type*) [Group G] : Prop :=
  ∀ x y : G, Finite (Subgroup.closure ({x, y} : Set G))

/--
Does there exist an infinite finitely generated residually finite binary finite group all of
whose Sylow subgroups are finite?

A. V. Rozhkov (1997) showed that such a group does exist if the condition of finiteness of the
Sylow subgroups is weakened to local finiteness.
-/
@[category research open, question, AMS 20]
theorem kourovka_9_77 :
    ∃ (G : Type) (_ : Group G), Infinite G ∧ Group.FG G ∧ Group.ResiduallyFinite G ∧
      IsBinaryFinite G ∧ ∀ p : ℕ, p.Prime → ∀ P : Sylow p G, Finite P := by
  sorry

/-- Every finite group is binary finite. -/
@[category test, AMS 20]
theorem isBinaryFinite_of_finite (G : Type*) [Group G] [Finite G] : IsBinaryFinite G := by
  intro x y
  infer_instance

end Kourovka.«9.77»
