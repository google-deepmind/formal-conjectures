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

open CategoryTheory

/-!
# Thompson's group $F$ inside torsion-free groups of type $F_\infty$

Kourovka Notebook Problem 21.140 asks whether every torsion-free group of type $F_\infty$ with
infinite cohomological dimension contains a subgroup isomorphic to Thompson's group $F$.

A group has type $F_\infty$ if it has a classifying space with finite $n$-skeleton for every $n$.
Equivalently, it is finitely presented and of type $\mathrm{FP}_\infty$: the trivial module
$\mathbb{Z}$ admits a projective resolution by finitely generated $\mathbb{Z}G$-modules. The
cohomological dimension of $G$ is infinite if, for every $n$, some $\mathbb{Z}G$-module has
nonzero cohomology in degree $n$. Thompson's group $F$ is the group with presentation
$\langle x_0,x_1\mid [x_0 x_1^{-1},x_0^{-1}x_1 x_0]=[x_0 x_1^{-1},x_0^{-2}x_1 x_0^2]=1\rangle$.
The December 2026 Kourovka Notebook lists Problem 21.140 with no solution comment.

*References:*
- [Kou26] The Kourovka Notebook, 21st edition, 2026. arXiv:1401.0300. Problem 21.140.
- K. S. Brown and R. Geoghegan, *An infinite-dimensional torsion-free $\mathrm{FP}_\infty$
  group*, Invent. Math. **77** (1984), 367--381.
-/

@[expose] public section

namespace FInfinityThompsonSubgroup

/-- The two standard relators in the finite presentation of Thompson's group $F$. -/
def thompsonFRelations : Set (FreeGroup (Fin 2)) :=
  let x0 : FreeGroup (Fin 2) := FreeGroup.of 0
  let x1 : FreeGroup (Fin 2) := FreeGroup.of 1
  let comm := fun u v : FreeGroup (Fin 2) => u * v * u⁻¹ * v⁻¹
  {comm (x0 * x1⁻¹) (x0⁻¹ * x1 * x0),
    comm (x0 * x1⁻¹) ((x0 ^ 2)⁻¹ * x1 * x0 ^ 2)}

/-- Thompson's group $F$, defined by its standard finite presentation on two generators. -/
abbrev ThompsonF :=
  PresentedGroup thompsonFRelations

/-- A representation is finitely generated if it is finitely generated as a module over the
integral group algebra. -/
def IsFinitelyGeneratedRep {G : Type} [Group G] (A : Rep ℤ G) : Prop :=
  Module.Finite (MonoidAlgebra ℤ G) A.ρ.asModule

/-- A group has type $\mathrm{FP}_\infty$ if the trivial module $\mathbb{Z}$ has a projective
resolution by finitely generated modules over the integral group algebra. -/
def IsTypeFPInfinity (G : Type) [Group G] : Prop :=
  ∃ P : ProjectiveResolution (Rep.trivial ℤ G ℤ),
    ∀ n : ℕ, IsFinitelyGeneratedRep (P.complex.X n)

/-- A group has type $F_\infty$ if it is finitely presented and of type $\mathrm{FP}_\infty$.
This is equivalent to admitting a classifying space with finite $n$-skeleton for every $n$. -/
def IsTypeFInfinity (G : Type) [Group G] : Prop :=
  Group.IsFinitelyPresented G ∧ IsTypeFPInfinity G

/-- A group has infinite cohomological dimension if every degree contains a nonzero cohomology
group for some module. -/
def HasInfiniteCohomologicalDimension (G : Type) [Group G] : Prop :=
  ∀ n : ℕ, ∃ A : Rep ℤ G, ¬ Subsingleton (groupCohomology A n)

/-- The trivial group is torsion-free. -/
@[category test, AMS 20]
theorem isTorsionFree_punit : ∀ g : PUnit, IsOfFinOrder g → g = 1 := by
  intro g _
  exact Subsingleton.elim g 1

/-- The trivial group does not have infinite cohomological dimension. -/
@[category test, AMS 20]
theorem not_hasInfiniteCohomologicalDimension_punit :
    ¬ HasInfiniteCohomologicalDimension PUnit := by
  intro h
  obtain ⟨A, hA⟩ := h 1
  have hzero := isZero_groupCohomology_succ_of_subsingleton (k := ℤ) (G := PUnit) A 0
  exact hA ((ModuleCat.isZero_iff_subsingleton).1 hzero)

/-- Thompson's group $F$ contains a subgroup isomorphic to itself. -/
@[category test, AMS 20]
theorem thompsonF_contains_copy :
    ∃ K : Subgroup ThompsonF, Nonempty (K ≃* ThompsonF) :=
  ⟨⊤, ⟨Subgroup.topEquiv⟩⟩

/-- Thompson's group $F$ is finitely presented. -/
@[category test, AMS 20]
theorem isFinitelyPresented_thompsonF : Group.IsFinitelyPresented ThompsonF := by
  have : Finite thompsonFRelations := by
    dsimp [thompsonFRelations]
    infer_instance
  infer_instance

/-- A finitely generated free group of finite rank is finitely presented. -/
@[category test, AMS 20]
theorem isFinitelyPresented_freeGroup (n : ℕ) :
    Group.IsFinitelyPresented (FreeGroup (Fin n)) :=
  inferInstance

/-- **Kourovka Notebook Problem 21.140.** Must a torsion-free group of type $F_\infty$ with
infinite cohomological dimension contain a copy of Thompson's group $F$? -/
@[category research open, question, AMS 20]
theorem kourovka_21_140 :
    ∀ (G : Type) [Group G],
      (∀ g : G, IsOfFinOrder g → g = 1) →
        IsTypeFInfinity G →
          HasInfiniteCohomologicalDimension G →
            ∃ H : Subgroup G, Nonempty (H ≃* ThompsonF) := by
  sorry

end FInfinityThompsonSubgroup
