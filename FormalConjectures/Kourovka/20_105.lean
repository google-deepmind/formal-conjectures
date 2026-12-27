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
# Perfect locally nilpotent $p$-groups with hypercentral proper subgroups

Kourovka Notebook Problem 20.105 asks whether there is a perfect locally nilpotent $p$-group,
for some prime $p$, whose proper subgroups are hypercentral.

A group is perfect if it equals its commutator subgroup. A group is locally nilpotent if every
finitely generated subgroup is nilpotent. A $p$-group is a group in which every element has
$p$-power order. A group is hypercentral if its transfinite upper central series reaches the
whole group. The series starts at the trivial subgroup, takes the preimage of the centre of the
quotient at successor ordinals, and takes unions at limit ordinals. The December 2026 Kourovka
Notebook lists Problem 20.105 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 20.105.
- A. O. Asar, *Locally nilpotent $p$-groups whose proper subgroups are hypercentral or
  nilpotent-by-Chernikov*, J. London Math. Soc. **61** (2000), 411--422.
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 16.5(a),
  which asks the equivalent question for locally finite $p$-groups.
-/

@[expose] public section

namespace Kourovka.«20.105»

/-- A group is locally nilpotent if every finitely generated subgroup is nilpotent. -/
def IsLocallyNilpotent (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Group.IsNilpotent H

/-- The transfinite upper central series, including unions at limit ordinals. -/
noncomputable def upperCentralSeriesOrd (G : Type*) [Group G] (o : Ordinal) :
    Σ' H : Subgroup G, H.Characteristic :=
  o.limitRecOn
    ⟨⊥, inferInstance⟩
    (fun _ ih =>
      let _ := ih.2
      ⟨Subgroup.upperCentralSeriesStep ih.1, inferInstance⟩)
    (fun o _ ih =>
      have : ∀ β : Set.Iio o, ((ih β.1 β.2).1).Characteristic := fun β => (ih β.1 β.2).2
      ⟨⨆ β : Set.Iio o, (ih β.1 β.2).1, inferInstance⟩)

/-- A group is hypercentral if some term of its transfinite upper central series is the whole
group. -/
def IsHypercentral (G : Type*) [Group G] : Prop :=
  ∃ o : Ordinal.{0}, (upperCentralSeriesOrd G o).1 = ⊤

/-- The trivial group is perfect. -/
@[category test, AMS 20]
theorem isPerfect_punit : Group.IsPerfect PUnit :=
  ⟨Subsingleton.elim _ _⟩

/-- Every commutative group is locally nilpotent. -/
@[category test, AMS 20]
theorem isLocallyNilpotent_of_commGroup (G : Type*) [CommGroup G] : IsLocallyNilpotent G :=
  fun _ _ => inferInstance

/-- A cyclic group of prime order is a $p$-group. -/
@[category test, AMS 20]
theorem isPGroup_zmod_two : IsPGroup 2 (Multiplicative (ZMod 2)) := by
  intro g
  refine ⟨1, ?_⟩
  have : g ^ 2 = 1 := by
    revert g
    decide
  simpa using this

/-- The trivial group is hypercentral. -/
@[category test, AMS 20]
theorem isHypercentral_punit : IsHypercentral PUnit :=
  ⟨0, Subsingleton.elim _ _⟩

/-- Every commutative group is hypercentral, since its centre is the whole group. -/
@[category test, AMS 20]
theorem isHypercentral_of_commGroup (G : Type*) [CommGroup G] : IsHypercentral G := by
  refine ⟨1, ?_⟩
  have hstep : (upperCentralSeriesOrd G (0 + 1)).1 =
      Subgroup.upperCentralSeriesStep (⊥ : Subgroup G) := by
    unfold upperCentralSeriesOrd
    rw [Ordinal.limitRecOn_add_one, Ordinal.limitRecOn_zero]
  have h1 : (1 : Ordinal) = 0 + 1 := by simp
  rw [h1, hstep]
  ext x
  constructor
  · intro _
    trivial
  · intro _ y
    have hxy : x * y = y * x := mul_comm x y
    simp [commutatorElement_def, hxy]






/-- **Kourovka Notebook Problem 20.105.** Is there a perfect locally nilpotent $p$-group, for
some prime $p$, whose proper subgroups are hypercentral? The group is required to be
nontrivial, since the trivial group would otherwise answer the question positively. -/
@[category research open, question, AMS 20]
theorem kourovka_20_105 :
    ∃ (p : ℕ) (_ : p.Prime) (G : Type) (_ : Group G),
      Nontrivial G ∧ Group.IsPerfect G ∧ IsLocallyNilpotent G ∧ IsPGroup p G ∧
        ∀ H : Subgroup G, H ≠ ⊤ → IsHypercentral H := by
  sorry

end Kourovka.«20.105»
