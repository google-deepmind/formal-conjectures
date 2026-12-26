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
# Problem 16.5

by A. O. Asar

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.5.
-/

@[expose] public section

namespace Kourovka.«16.5»

/-- A group is *locally finite* if every finitely generated subgroup is finite. -/
def IsLocallyFiniteGroup (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FG → Finite H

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

/-- A group is *hypercentral* if some term of its transfinite upper central series is the whole
group. -/
def IsHypercentral (G : Type*) [Group G] : Prop :=
  ∃ o : Ordinal.{0}, (upperCentralSeriesOrd G o).1 = ⊤

/--
(a) Does there exist a nontrivial perfect locally finite $p$-group, for some prime $p$,
all of whose proper subgroups are hypercentral?

The trivial group is excluded, since it is perfect and has no proper subgroups.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_5.parts.i :
    ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ Nontrivial G ∧
      Group.IsPerfect G ∧ IsLocallyFiniteGroup G ∧ IsPGroup p G ∧
      ∀ H : Subgroup G, H ≠ ⊤ → IsHypercentral H := by
  sorry

/--
(b) Does there exist a nontrivial perfect locally finite $p$-group, for some prime $p$,
all of whose proper subgroups are solvable?

The trivial group is excluded, since it is perfect and has no proper subgroups.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_5.parts.ii :
    ∃ (p : ℕ) (G : Type) (_ : Group G), p.Prime ∧ Nontrivial G ∧
      Group.IsPerfect G ∧ IsLocallyFiniteGroup G ∧ IsPGroup p G ∧
      ∀ H : Subgroup G, H ≠ ⊤ → Group.IsSolvable H := by
  sorry

/-- Every commutative group is hypercentral, since its centre is the whole group. -/
@[category test, AMS 20]
theorem isHypercentral_of_commGroup (G : Type) [CommGroup G] : IsHypercentral G := by
  refine ⟨1, ?_⟩
  have hstep : (upperCentralSeriesOrd G (0 + 1)).1 =
      Subgroup.upperCentralSeriesStep (⊥ : Subgroup G) := by
    unfold upperCentralSeriesOrd
    rw [Ordinal.limitRecOn_add_one, Ordinal.limitRecOn_zero]
  rw [zero_add] at hstep
  rw [hstep]
  ext x
  simp only [Subgroup.mem_top, iff_true]
  intro y
  simp [commutatorElement_def, mul_comm x y]

end Kourovka.«16.5»
