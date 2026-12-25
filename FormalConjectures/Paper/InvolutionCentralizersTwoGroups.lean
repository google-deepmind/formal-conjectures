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
# Involution centralizers in 2-groups

Kourovka Notebook Problem 20.97 asks whether a $2$-group is locally finite if the centralizer of
every involution is locally finite.

A $2$-group is a group in which the order of every element is a power of $2$. An involution is an
element of order $2$. A group is locally finite if every finite subset generates a finite subgroup.
The December 2026 Kourovka Notebook lists Problem 20.97 with no solution comment. Negative
answers to the related problems 18.96, 20.56, and 21.96 concern periodic groups that need not be
$2$-groups.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.97.
-/

@[expose] public section

namespace InvolutionCentralizersTwoGroups

/-- A group is locally finite if every finite subset generates a finite subgroup. -/
def IsLocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Finite → Finite (Subgroup.closure S)

/-- An involution is an element of order $2$. -/
def IsInvolution {G : Type*} [Group G] (t : G) : Prop :=
  orderOf t = 2

/-- Every finite group is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFinite_of_finite (G : Type*) [Group G] [Finite G] : IsLocallyFinite G := by
  intro S _
  infer_instance

/-- The identity is not an involution. -/
@[category test, AMS 20]
theorem not_isInvolution_one (G : Type*) [Group G] : ¬ IsInvolution (1 : G) := by
  simp [IsInvolution]

/-- Every element of the centralizer of $t$ commutes with $t$. -/
@[category test, AMS 20]
theorem commute_of_mem_centralizer {G : Type*} [Group G] {t g : G}
    (hg : g ∈ Subgroup.centralizer ({t} : Set G)) : t * g = g * t :=
  (Subgroup.mem_centralizer_iff.mp hg) t (Set.mem_singleton t)

/-- The trivial group is a $2$-group. -/
@[category test, AMS 20]
theorem isPGroup_two_of_subsingleton (G : Type*) [Group G] [Subsingleton G] : IsPGroup 2 G :=
  IsPGroup.of_subsingleton 2 G

/-- A subgroup of a locally finite group is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFinite_subgroup {G : Type*} [Group G] (hG : IsLocallyFinite G)
    (H : Subgroup G) : IsLocallyFinite H := by
  intro S hS
  let S' : Set G := Subtype.val '' S
  have hS' : S'.Finite := hS.image _
  have hfin : Finite (Subgroup.closure S') := hG S' hS'
  have hmap : (Subgroup.closure S).map H.subtype = Subgroup.closure S' :=
    MonoidHom.map_closure H.subtype S
  have : Finite ((Subgroup.closure S).map H.subtype) := by
    rw [hmap]
    exact hfin
  exact Finite.of_equiv _
    (Subgroup.equivMapOfInjective (Subgroup.closure S) H.subtype H.subtype_injective).symm.toEquiv

/--
Kourovka Notebook Problem 20.97. Is a $2$-group locally finite if the centralizer of every
involution is locally finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_20_97 :
    ∀ (G : Type) [Group G], IsPGroup 2 G →
      (∀ t : G, IsInvolution t →
        IsLocallyFinite (Subgroup.centralizer ({t} : Set G))) →
        IsLocallyFinite G := by
  sorry

end InvolutionCentralizersTwoGroups
