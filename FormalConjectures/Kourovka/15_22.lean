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
# Problem 15.22

by V. V. Belyaev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 15.22.
-/

@[expose] public section

namespace Kourovka.«15.22»

/-- A permutation group is *barely transitive* if it is infinite and transitive and every proper
subgroup has only finite orbits (Problem 15.20). -/
def IsBarelyTransitive {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  Infinite G ∧ MulAction.IsPretransitive G Ω ∧
    ∀ H : Subgroup G, H ≠ ⊤ → ∀ x : Ω, (MulAction.orbit H x).Finite

/-- A permutation group is *finitary* if each of its elements moves only finitely many points. -/
def IsFinitary {Ω : Type*} (G : Subgroup (Equiv.Perm Ω)) : Prop :=
  ∀ g : G, {x : Ω | (g : Equiv.Perm Ω) x ≠ x}.Finite

/--
A permutation group is said to be finitary if each of its elements moves only finitely many
points. Do there exist finitary barely transitive groups?
-/
@[category research open, question, AMS 20]
theorem kourovka_15_22 :
    ∃ (Ω : Type) (G : Subgroup (Equiv.Perm Ω)), IsFinitary G ∧ IsBarelyTransitive G := by
  sorry

/-- Every permutation group on a finite set is finitary. -/
@[category test, AMS 20]
theorem isFinitary_of_finite {Ω : Type*} [Finite Ω] (G : Subgroup (Equiv.Perm Ω)) :
    IsFinitary G := by
  intro g
  exact Set.toFinite _

end Kourovka.«15.22»
