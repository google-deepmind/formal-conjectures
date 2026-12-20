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
public import TauCeti.AlgebraicGeometry.AbelianVariety.Hom.Basic

/-!
# Rational points of abelian varieties

Rational points are sections over $\operatorname{Spec} K$. The group law is inherited
from the group object and written additively using `Additive`.

*Reference:* [Tau Ceti's abelian varieties](https://github.com/TauCetiProject/TauCeti/blob/afb1aacb3632d3236eee756ea1683290c07270a3/TauCeti/AlgebraicGeometry/AbelianVariety/Basic.lean).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K]

/-- The additive group of $K$-rational points of an abelian variety. -/
abbrev Point (A : AbelianVariety K) :=
  Additive (Over.mk (𝟙 (Spec (.of K))) ⟶ A.toOver)

instance (A : AbelianVariety K) : AddCommGroup A.Point := inferInstance

namespace Point

variable {A B C : AbelianVariety K}

/-- The underlying scheme point of a rational point. -/
def toSchemePoint (p : A.Point) : A.toScheme :=
  p.toMul.left (IsLocalRing.closedPoint K)

@[category API, AMS 14]
lemma toSchemePoint_injective [IsAlgClosed K] :
    Function.Injective (toSchemePoint : A.Point → A.toScheme) := by
  intro p q h
  apply Additive.ext
  apply Over.OverMorphism.ext
  exact AlgebraicGeometry.ext_of_apply_closedPoint_eq A.toOver.hom
    p.toMul.w q.toMul.w h

/-- A homomorphism of abelian varieties induces a homomorphism on rational points. -/
def map (f : A ⟶ B) : A.Point →+ B.Point where
  toFun p := Additive.ofMul (p.toMul ≫ Hom.toOverHom f)
  map_zero' := by
    change ((1 : Over.mk (𝟙 (Spec (.of K))) ⟶ A.toOver) ≫ Hom.toOverHom f) = 1
    exact MonObj.one_comp _
  map_add' p q := by
    change ((p.toMul * q.toMul) ≫ Hom.toOverHom f) =
      (p.toMul ≫ Hom.toOverHom f) * (q.toMul ≫ Hom.toOverHom f)
    exact MonObj.mul_comp _ _ _

@[simp, category API, AMS 14]
lemma map_id (p : A.Point) : map (𝟙 A) p = p := by
  change Additive.ofMul (p.toMul ≫ Hom.toOverHom (𝟙 A)) = p
  rw [Hom.toOverHom_id, Category.comp_id]
  rfl

@[simp, category API, AMS 14]
lemma map_comp (f : A ⟶ B) (g : B ⟶ C) (p : A.Point) :
    map (f ≫ g) p = map g (map f p) := by
  change Additive.ofMul (p.toMul ≫ Hom.toOverHom (f ≫ g)) =
    Additive.ofMul ((p.toMul ≫ Hom.toOverHom f) ≫ Hom.toOverHom g)
  rw [Hom.toOverHom_comp, Category.assoc]

@[simp, category API, AMS 14]
lemma toSchemePoint_map (f : A ⟶ B) (p : A.Point) :
    (map f p).toSchemePoint = Hom.toSchemeHom f p.toSchemePoint := rfl

end Point

/-- The rational points whose underlying scheme points lie in $Z$. -/
def pointsIn (A : AbelianVariety K) (Z : Set A.toScheme) : Set A.Point :=
  Point.toSchemePoint ⁻¹' Z

@[simp, category API, AMS 14]
lemma Point.mem_pointsIn {A : AbelianVariety K} (p : A.Point) (Z : Set A.toScheme) :
    p ∈ pointsIn A Z ↔ p.toSchemePoint ∈ Z := Iff.rfl

end TauCeti.AlgebraicGeometry.AbelianVariety
