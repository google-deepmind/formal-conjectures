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
# Problem 18.113

by A. K. Shlëpkin

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.113.
-/

@[expose] public section

namespace Kourovka.«18.113»

/--
A group $G$ is saturated with groups from $M$ (Kourovka Problem 14.101) if every finite subgroup
of $G$ is contained in a subgroup isomorphic to some group in $M$.
-/
def IsSaturatedWith (G : Type) [Group G] (M : Finset FiniteGrp.{0}) : Prop :=
  ∀ K : Subgroup G, Finite K → ∃ L : Subgroup G, K ≤ L ∧ ∃ S ∈ M, Nonempty (L ≃* S)

/--
Let $M$ be a finite set of finite nonabelian simple groups. Is every periodic group saturated
with groups from $M$ isomorphic to one of the groups in $M$?
-/
@[category research open, question, AMS 20]
theorem kourovka_18_113 :
    ∀ M : Finset FiniteGrp.{0},
      (∀ S ∈ M, IsSimpleGroup S ∧ ¬ IsMulCommutative S) →
      ∀ (G : Type) (_ : Group G), IsMulTorsion G → IsSaturatedWith G M →
        ∃ S ∈ M, Nonempty (G ≃* S) := by
  sorry

/-- Every finite group is saturated with the singleton consisting of itself. -/
@[category test, AMS 20]
theorem isSaturatedWith_self (S : FiniteGrp.{0}) [DecidableEq FiniteGrp.{0}] :
    IsSaturatedWith S {S} := by
  intro K _
  exact ⟨⊤, le_top, S, Finset.mem_singleton_self S, ⟨Subgroup.topEquiv⟩⟩

end Kourovka.«18.113»
