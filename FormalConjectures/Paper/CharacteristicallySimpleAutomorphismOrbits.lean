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
# Characteristically simple groups with finitely many automorphism orbits

Kourovka Notebook Problem 21.39 asks whether there is a locally finite, characteristically
simple group with finitely many orbits under automorphisms that is not residually finite.

A group is locally finite if every finite subset generates a finite subgroup. It is
characteristically simple if its only characteristic subgroups are the trivial subgroup and
the whole group. The automorphism group acts on the underlying set of the group, and the
orbits of that action are the automorphism orbits. A group is residually finite if the
intersection of its finite-index normal subgroups is trivial.

Apps constructed residually finite examples of this kind. Dantas and de Melo asked whether
a non-residually-finite example exists. The December 2026 Kourovka Notebook lists Problem
21.39 with no solution comment. A May 2026 paper of Dantas and de Sousa studies related
families of groups with finitely many automorphism orbits and does not claim a solution of
this question.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.39.
- [Ap83] A. B. Apps, *On the structure of $\aleph_0$-categorical groups*, J. Algebra **81**
  (1983), 320--339.
- [DS26] A. C. Dantas and J. F. de Sousa, *Some families of locally graded groups with
  finitely many orbits under automorphisms*, arXiv:2605.02090, 2026.
-/

@[expose] public section

namespace CharacteristicallySimpleAutomorphismOrbits

/-- A group is locally finite if every finite subset generates a finite subgroup. -/
def IsLocallyFinite (G : Type*) [Group G] : Prop :=
  ∀ s : Finset G, Finite (Subgroup.closure (s : Set G))

/-- A group is characteristically simple if its only characteristic subgroups are the trivial
subgroup and the whole group. -/
def IsCharacteristicallySimple (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.Characteristic → H = ⊥ ∨ H = ⊤

/-- A group has finitely many automorphism orbits if the natural action of its automorphism
group has finitely many orbits. -/
def HasFinitelyManyAutomorphismOrbits (G : Type*) [Group G] : Prop :=
  Finite (Quotient (MulAction.orbitRel (MulAut G) G))

/-- Every finite group is locally finite. -/
@[category test, AMS 20]
theorem isLocallyFinite_of_finite (G : Type*) [Group G] [Finite G] : IsLocallyFinite G :=
  fun _ => inferInstance

/-- Every finite group is residually finite. -/
@[category test, AMS 20]
theorem residuallyFinite_of_finite (G : Type*) [Group G] [Finite G] :
    Group.ResiduallyFinite G :=
  inferInstance

/-- Every finite group has finitely many automorphism orbits. -/
@[category test, AMS 20]
theorem hasFinitelyManyAutomorphismOrbits_of_finite (G : Type*) [Group G] [Finite G] :
    HasFinitelyManyAutomorphismOrbits G :=
  Quotient.finite _

/-- The trivial group is characteristically simple. -/
@[category test, AMS 20]
theorem isCharacteristicallySimple_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    IsCharacteristicallySimple G := by
  intro H _
  right
  ext x
  simp [Subsingleton.elim x 1]

/-- A simple group is characteristically simple. -/
@[category test, AMS 20]
theorem isCharacteristicallySimple_of_isSimpleGroup (G : Type*) [Group G] [IsSimpleGroup G] :
    IsCharacteristicallySimple G := by
  intro H hH
  have := hH
  exact IsSimpleGroup.eq_bot_or_eq_top_of_normal H

/--
Are there locally finite, characteristically simple groups with finitely many orbits under
automorphisms that are not residually finite?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_39 :
    ∃ (G : Type) (_ : Group G),
      IsLocallyFinite G ∧ IsCharacteristicallySimple G ∧
        HasFinitelyManyAutomorphismOrbits G ∧ ¬ Group.ResiduallyFinite G := by
  sorry

end CharacteristicallySimpleAutomorphismOrbits
