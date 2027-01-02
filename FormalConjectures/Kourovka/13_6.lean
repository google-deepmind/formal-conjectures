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
# Problem 13.6

by V. V. Belyaev

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 13.6.
-/

@[expose] public section

namespace Kourovka.«13.6»

/-- A group is *locally finite* if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

/-- A group is *almost soluble* if it has a soluble subgroup of finite index. -/
def IsAlmostSoluble (G : Type*) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ Group.IsSolvable H

/--
(B. Hartley). Is it true that a locally finite group containing an element with Chernikov
centralizer is almost soluble?
-/
@[category research open, question, AMS 20]
theorem kourovka_13_6 :
    ∀ (G : Type) [Group G], IsLocallyFiniteGroup G →
      (∃ g : G, IsChernikov (Subgroup.centralizer ({g} : Set G))) →
      IsAlmostSoluble G := by
  sorry

/-- Every abelian group is almost soluble. -/
@[category test, AMS 20]
theorem isAlmostSoluble_of_commGroup (G : Type*) [CommGroup G] : IsAlmostSoluble G :=
  ⟨⊤, inferInstance, inferInstance⟩

end Kourovka.«13.6»
