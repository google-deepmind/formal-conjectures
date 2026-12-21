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
public import TauCeti.AlgebraicGeometry.Cohomology.Basic

/-!
# Scalars on coherent cohomology

Global functions act on a sheaf of modules and hence on its cohomology.
A structural morphism to $\operatorname{Spec} K$ restricts this action to $K$.

*Reference:* [Stacks Project, Cohomology of Modules](https://stacks.math.columbia.edu/tag/01DZ).
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory Opposite

namespace TauCeti.AlgebraicGeometry.Scheme.Modules

universe u

variable {X : AlgebraicGeometry.Scheme.{u}}

/-- Multiplication by a global function on a sheaf of modules. -/
def scalarEnd (M : X.Modules) (r : Γ(X, ⊤)) : M ⟶ M where
  val := {
    app := fun U ↦
      let : CommRing (X.ringCatSheaf.obj.obj U) := inferInstanceAs (CommRing Γ(X, U.unop))
      ModuleCat.ofHom
        (LinearMap.lsmul (X.ringCatSheaf.obj.obj U) (M.val.obj U)
          (X.ringCatSheaf.obj.map (homOfLE (show U.unop ≤ ⊤ from le_top)).op r))
    naturality := by
      rintro ⟨U⟩ ⟨V⟩ f
      ext x
      change (X.ringCatSheaf.obj.map (homOfLE (show V ≤ ⊤ from le_top)).op r) •
          (M.val.map f x : M.val.obj (op V)) =
        M.val.map f
          ((X.ringCatSheaf.obj.map (homOfLE (show U ≤ ⊤ from le_top)).op r) • x)
      rw [M.val.map_smul]
      congr 1
      change X.ringCatSheaf.obj.map _ r =
        X.ringCatSheaf.obj.map f (X.ringCatSheaf.obj.map _ r)
      exact congrArg
        (fun φ : X.ringCatSheaf.obj.obj (op ⊤) ⟶ X.ringCatSheaf.obj.obj (op V) ↦ φ r)
        (X.ringCatSheaf.obj.map_comp
          (homOfLE (show U ≤ ⊤ from le_top)).op f) }

@[simp, category API, AMS 14]
lemma scalarEnd_app (M : X.Modules) (r : Γ(X, ⊤)) (U : X.Opens) (x : Γ(M, U)) :
    (scalarEnd M r).app U x = X.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op r • x := rfl

@[simp, category API, AMS 14]
lemma scalarEnd_one (M : X.Modules) : scalarEnd M 1 = 𝟙 M := by
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  ext x
  simp

@[simp, category API, AMS 14]
lemma scalarEnd_zero (M : X.Modules) : scalarEnd M 0 = 0 := by
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  ext x
  simp

@[category API, AMS 14]
lemma scalarEnd_add (M : X.Modules) (r s : Γ(X, ⊤)) :
    scalarEnd M (r + s) = scalarEnd M r + scalarEnd M s := by
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  ext x
  simp [add_smul]

@[category API, AMS 14]
lemma scalarEnd_mul (M : X.Modules) (r s : Γ(X, ⊤)) :
    scalarEnd M (r * s) = (scalarEnd M s ≫ scalarEnd M r) := by
  apply AlgebraicGeometry.Scheme.Modules.hom_ext
  intro U
  ext x
  simp only [AlgebraicGeometry.Scheme.Modules.Hom.comp_app,
    AddCommGrpCat.comp_apply, scalarEnd_app, map_mul, mul_smul]

/-- The action of global functions on cohomology, as additive endomorphisms. -/
def cohomologyScalars (M : X.Modules) (i : ℕ) : Γ(X, ⊤) →+* AddMonoid.End (Cohomology M i) where
  toFun r := ((cohomologyFunctor X i).map (scalarEnd M r)).hom
  map_one' := by rw [scalarEnd_one, CategoryTheory.Functor.map_id]; rfl
  map_zero' := by rw [scalarEnd_zero, CategoryTheory.Functor.map_zero]; rfl
  map_add' r s := by rw [scalarEnd_add, CategoryTheory.Functor.map_add]; rfl
  map_mul' r s := by rw [scalarEnd_mul, CategoryTheory.Functor.map_comp]; rfl

/-- Coherent cohomology is a vector space over the base field. -/
abbrev cohomologyModule {K : Type u} [Field K] (f : X ⟶ Spec (.of K))
    (M : X.Modules) (i : ℕ) : Module K (Cohomology M i) :=
  Module.compHom _ ((cohomologyScalars M i).comp
    ((Scheme.ΓSpecIso (.of K)).inv ≫ f.appTop).hom)

end TauCeti.AlgebraicGeometry.Scheme.Modules
