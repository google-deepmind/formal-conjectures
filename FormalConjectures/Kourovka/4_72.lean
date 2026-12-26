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
# Problem 4.72

by A. L. Shmel'kin

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 4.72.
-/

@[expose] public section

namespace Kourovka.«4.72»

/-- A class of groups, represented by a predicate on groups. -/
abbrev GroupClass := ∀ (G : Type) [Group G], Prop

/-- A class of groups is a *variety* if it consists of all groups satisfying some fixed set of
identities, written as words in countably many variables. -/
def IsVariety (V : GroupClass) : Prop :=
  ∃ W : Set (FreeGroup ℕ), ∀ (G : Type) [Group G],
    V G ↔ ∀ w ∈ W, ∀ f : FreeGroup ℕ →* G, f w = 1

/-- $H$ is a free group in the variety $V$ on some set of generators. -/
def IsFreeInVariety (V : GroupClass) (H : Type) [Group H] : Prop :=
  V H ∧ ∃ (X : Type) (ι : X → H),
    ∀ (K : Type) [Group K], V K → ∀ f : X → K,
      ∃! φ : H →* K, ∀ x : X, φ (ι x) = f x

/-- $H$ is residually torsion-free nilpotent: every non-identity element survives under a
homomorphism to a torsion-free nilpotent group. -/
def IsResiduallyTorsionFreeNilpotent (H : Type) [Group H] : Prop :=
  ∀ h : H, h ≠ 1 →
    ∃ (N : Type) (_ : Group N), Group.IsNilpotent N ∧ Monoid.IsTorsionFree N ∧
      ∃ φ : H →* N, φ h ≠ 1

/--
Is it true that every variety of groups whose free groups are residually nilpotent torsion-free
is either soluble or coincides with the variety of all groups?

A variety is soluble if every group in it is soluble.
-/
@[category research open, question, AMS 20]
theorem kourovka_4_72 :
    ∀ V : GroupClass, IsVariety V →
      (∀ (H : Type) [Group H], IsFreeInVariety V H → IsResiduallyTorsionFreeNilpotent H) →
      (∀ (G : Type) [Group G], V G → Group.IsSolvable G) ∨
        (∀ (G : Type) [Group G], V G) := by
  sorry

/-- Every torsion-free nilpotent group is residually torsion-free nilpotent. -/
@[category test, AMS 20]
theorem isResiduallyTorsionFreeNilpotent_of_isNilpotent (H : Type) [Group H]
    (hn : Group.IsNilpotent H) (ht : Monoid.IsTorsionFree H) :
    IsResiduallyTorsionFreeNilpotent H := by
  intro h hh
  exact ⟨H, inferInstance, hn, ht, MonoidHom.id H, hh⟩

end Kourovka.«4.72»
