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
# The Haagerup property for one-relator groups

Kourovka Notebook Problem 21.30 asks whether every one-relator group has the Haagerup property.

A discrete group $G$ has the Haagerup property, also called Gromov's a-T-menability, if it
admits a metrically proper isometric action on a real Hilbert space. A one-relator group is a
quotient of a free group by the normal closure of a single relator. The statement below is
restricted to finitely generated one-relator groups. A countably generated one-relator group that is not finitely generated
is a free product of a finitely generated one-relator group with a free group, and the
Haagerup property passes to free products, so the countably generated case reduces to the
finitely generated case. This reduction is stated only for countably generated groups:
under the definition of metric properness below, an uncountable discrete group cannot have
the Haagerup property. The December 2026 Kourovka Notebook lists Problem 21.30 with no
solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.30.
- P.-A. Cherix, M. Cowling, P. Jolissaint, P. Julg, and A. Valette, *Groups with the
  Haagerup Property*, Birkhäuser, 2001.
-/

@[expose] public section

namespace HaagerupOneRelatorGroups

/-- A finitely generated one-relator group, presented by one relator on `n` generators. -/
abbrev OneRelatorGroup (n : ℕ) (r : FreeGroup (Fin n)) :=
  PresentedGroup ({r} : Set (FreeGroup (Fin n)))

/-- An action of `G` on a metric space is isometric if each group element acts by an isometry. -/
def IsIsometricAction {G H : Type*} [Group G] [PseudoMetricSpace H] (α : G → H → H) : Prop :=
  (∀ x, α 1 x = x) ∧
    (∀ g h x, α (g * h) x = α g (α h x)) ∧
      ∀ g x y, dist (α g x) (α g y) = dist x y

/-- An action is metrically proper if, for every basepoint and every radius, only finitely many
group elements move the basepoint by at most that radius. -/
def IsMetricallyProper {G H : Type*} [Group G] [PseudoMetricSpace H] (α : G → H → H) : Prop :=
  ∀ x : H, ∀ R : ℝ, {g : G | dist (α g x) x ≤ R}.Finite

/-- A group has the Haagerup property if it admits a metrically proper isometric action on a
real Hilbert space. -/
def HasHaagerupProperty (G : Type*) [Group G] : Prop :=
  ∃ (H : Type) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℝ H) (_ : CompleteSpace H)
    (α : G → H → H), IsIsometricAction α ∧ IsMetricallyProper α

/-- The trivial action on a metric space is isometric. -/
@[category test, AMS 20 22]
theorem isIsometricAction_trivial {G H : Type*} [Group G] [PseudoMetricSpace H] :
    IsIsometricAction (G := G) (H := H) (fun _ x => x) :=
  ⟨fun _ => rfl, fun _ _ _ => rfl, fun _ _ _ => rfl⟩

/-- Every finite group has the Haagerup property, by the trivial action on $\mathbb{R}$. -/
@[category test, AMS 20 22]
theorem hasHaagerupProperty_of_finite (G : Type*) [Group G] [Finite G] :
    HasHaagerupProperty G := by
  refine ⟨ℝ, inferInstance, inferInstance, inferInstance, fun _ x => x,
    isIsometricAction_trivial (G := G) (H := ℝ), ?_⟩
  intro x R
  exact Set.toFinite _

/-- The Haagerup property is invariant under group isomorphism. -/
@[category test, AMS 20 22]
theorem hasHaagerupProperty_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (hG : HasHaagerupProperty G) : HasHaagerupProperty H := by
  obtain ⟨K, _, _, _, α, hiso, hprop⟩ := hG
  refine ⟨K, inferInstance, inferInstance, inferInstance, fun h x => α (e.symm h) x, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x
      simpa using hiso.1 x
    · intro g h x
      simpa [e.symm.map_mul] using hiso.2.1 (e.symm g) (e.symm h) x
    · intro g x y
      exact hiso.2.2 (e.symm g) x y
  · intro x R
    have hfin := hprop x R
    refine (hfin.image e).subset ?_
    intro h hh
    exact ⟨e.symm h, hh, e.apply_symm_apply h⟩

/-- A one-relator group with trivial relator is the free group on the same generators. -/
@[category test, AMS 20 22]
theorem oneRelatorGroup_one (n : ℕ) :
    Nonempty (OneRelatorGroup n 1 ≃* FreeGroup (Fin n)) := by
  have hbot : Subgroup.normalClosure ({(1 : FreeGroup (Fin n))} : Set _) = ⊥ := by
    simp [Subgroup.normalClosure_eq_bot_iff]
  exact ⟨(QuotientGroup.quotientMulEquivOfEq hbot).trans QuotientGroup.quotientBot⟩

/-- The trivial group has the Haagerup property. -/
@[category test, AMS 20 22]
theorem hasHaagerupProperty_punit : HasHaagerupProperty PUnit :=
  hasHaagerupProperty_of_finite PUnit

/-- **Kourovka Notebook Problem 21.30.** Does every finitely generated one-relator group have
the Haagerup property? -/
@[category research open, question, AMS 20 22]
theorem kourovka_21_30 :
    ∀ (n : ℕ) (r : FreeGroup (Fin n)), HasHaagerupProperty (OneRelatorGroup n r) := by
  sorry

end HaagerupOneRelatorGroups
