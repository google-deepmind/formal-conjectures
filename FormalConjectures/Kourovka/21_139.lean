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
# Bounded second Betti numbers in virtually compact special hyperbolic groups

Kourovka Notebook Problem 21.139 asks whether a hyperbolic group that is virtually compact
special, and whose finite-index subgroups have uniformly bounded second Betti numbers, must
be virtually free or virtually a surface group.

A group is hyperbolic when some finite Cayley graph is Gromov hyperbolic. A compact cube
complex is special in the sense of Haglund--Wise when it is nonpositively curved, each
hyperplane is embedded and two-sided, no hyperplane directly self-osculates, and no two
hyperplanes inter-osculate. A group is compact special when it is the fundamental group of
such a complex, and virtually compact special when a finite-index subgroup is compact
special. The second Betti number is the dimension of $H_2(G;\mathbb{Q})$. A surface group is
the fundamental group of a closed connected surface.

The December 2026 Kourovka Notebook lists Problem 21.139 with no solution comment. Wilton's
2026 paper characterises free and surface groups among cubulated hyperbolic groups by the
existence of one-ended infinite-index subgroups, which is a different hypothesis from a
uniform bound on second Betti numbers.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.139.
- [HW08] F. Haglund and D. T. Wise, *Special cube complexes*, Geom. Funct. Anal. **17**
  (2008), 1551--1620.
- [Wi26] H. Wilton, *Surface groups among cubulated hyperbolic and one-relator groups*,
  arXiv:2406.02121, 2026.
-/

@[expose] public section

open CategoryTheory

namespace Kourovka.«21.139»

/-- The second Betti number $\dim_{\mathbb{Q}} H_2(G;\mathbb{Q})$. -/
noncomputable def secondBetti (G : Type) [Group G] : ℕ :=
  Module.finrank ℚ (groupHomology (Rep.trivial ℚ G ℚ) 2)

/-- The second Betti numbers of finite-index subgroups are uniformly bounded. -/
def HasBoundedFiniteIndexSecondBetti (G : Type) [Group G] : Prop :=
  ∃ N : ℕ, ∀ H : Subgroup G, H.FiniteIndex → secondBetti H ≤ N

/-- The standard relator of the orientable surface group of genus $g$. -/
def orientableSurfaceRelator (g : ℕ) : FreeGroup (Fin g × Bool) :=
  ((List.finRange g).map fun i =>
      FreeGroup.of (i, false) * FreeGroup.of (i, true) *
        (FreeGroup.of (i, false))⁻¹ * (FreeGroup.of (i, true))⁻¹).prod

/-- The orientable surface group of genus $g$. -/
abbrev OrientableSurfaceGroup (g : ℕ) :=
  PresentedGroup ({orientableSurfaceRelator g} : Set (FreeGroup (Fin g × Bool)))

/-- The standard relator of the nonorientable surface group with $k$ crosscaps. -/
def nonorientableSurfaceRelator (k : ℕ) : FreeGroup (Fin k) :=
  ((List.finRange k).map fun i => FreeGroup.of i * FreeGroup.of i).prod

/-- The nonorientable surface group with $k$ crosscaps. -/
abbrev NonorientableSurfaceGroup (k : ℕ) :=
  PresentedGroup ({nonorientableSurfaceRelator k} : Set (FreeGroup (Fin k)))

/-- A surface group is the fundamental group of a closed connected surface. -/
def IsSurfaceGroup (G : Type) [Group G] : Prop :=
  (∃ g : ℕ, Nonempty (G ≃* OrientableSurfaceGroup g)) ∨
    ∃ k : ℕ, 1 ≤ k ∧ Nonempty (G ≃* NonorientableSurfaceGroup k)

/-- A group is virtually free if a finite-index subgroup is free. -/
def IsVirtuallyFree (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsFreeGroup H

/-- A group is virtually a surface group if a finite-index subgroup is a surface group. -/
def IsVirtuallySurfaceGroup (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsSurfaceGroup H

/-- Every finite group is hyperbolic. -/
@[category test, AMS 20]
theorem isHyperbolic_of_finite (G : Type) [Group G] [Finite G] : Group.IsHyperbolic G :=
  inferInstance

/-- The whole group has finite index. -/
@[category test, AMS 20]
theorem top_finiteIndex (G : Type) [Group G] : (⊤ : Subgroup G).FiniteIndex :=
  inferInstance

/-- A free group is virtually free. -/
@[category test, AMS 20]
theorem isVirtuallyFree_of_isFreeGroup (G : Type) [Group G] [IsFreeGroup G] :
    IsVirtuallyFree G :=
  ⟨⊤, inferInstance, IsFreeGroup.ofMulEquiv Subgroup.topEquiv⟩

/-- The orientable surface relator of genus $0$ is trivial. -/
@[category test, AMS 20]
theorem orientableSurfaceRelator_zero : orientableSurfaceRelator 0 = 1 := by
  simp [orientableSurfaceRelator]

/-- Opposite edges of a square are hyperplane-equivalent. -/
@[category test, AMS 20]
theorem hyperplaneRel_of_opposite (X : FiniteCubeComplex) {e e' : X.Cube 1}
    (h : X.Opposite e e') : X.hyperplaneRel e e' :=
  Relation.EqvGen.rel _ _ h

/--
Let $G$ be a hyperbolic group which is virtually compact special. Suppose that the set of
second Betti numbers of the finite-index subgroups of $G$ is bounded. Must $G$ be virtually
either a free group or a surface group?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_139 :
    ∀ (G : Type) [Group G],
      Group.IsHyperbolic G →
        IsVirtuallyCompactSpecial G →
          HasBoundedFiniteIndexSecondBetti G →
            IsVirtuallyFree G ∨ IsVirtuallySurfaceGroup G := by
  sorry

end Kourovka.«21.139»
