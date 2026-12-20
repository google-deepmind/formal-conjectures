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

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

/-!
# Dense rational points and potential density

Potential density means density of rational points after a finite extension of the ground
field. Density is taken in the Zariski topology on the base-changed scheme.

*Reference:* Gong, *On potential density of rational points on hyperkähler varieties*,
Introduction. [arXiv:2611.00311](https://arxiv.org/pdf/2611.00311).
-/

@[expose] public section

open CategoryTheory Limits AlgebraicGeometry

namespace AlgebraicGeometry.Scheme.Hom

universe u

variable {K : Type u} [Field K] {X : Scheme.{u}} (f : X ⟶ Spec (.of K))

/-- The $K$-rational points of $X$ are Zariski dense. -/
def HasDenseRationalPoints : Prop :=
  Dense (Set.range fun p : {p : Spec (.of K) ⟶ X // (p ≫ f) = 𝟙 _} =>
    p.1 (IsLocalRing.closedPoint K))

/-- Density of rational points expressed as density of the image of all sections. -/
theorem hasDenseRationalPoints_iff : f.HasDenseRationalPoints ↔
    Dense (Set.range fun p : {p : Spec (.of K) ⟶ X // (p ≫ f) = 𝟙 _} =>
      p.1 (IsLocalRing.closedPoint K)) := Iff.rfl

/-- The unique point of the spectrum of a field is rational. -/
@[simp]
theorem hasDenseRationalPoints_id : HasDenseRationalPoints (𝟙 (Spec (.of K))) := by
  rw [hasDenseRationalPoints_iff]
  apply Function.Surjective.denseRange
  intro x
  exact ⟨⟨𝟙 _, by simp⟩, Subsingleton.elim _ _⟩

/-- The rational points become Zariski dense after a finite extension of the ground field. -/
def IsPotentiallyDense : Prop :=
  ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
    (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))).HasDenseRationalPoints

/-- Potential density expressed using the projection of a base change. -/
theorem isPotentiallyDense_iff : f.IsPotentiallyDense ↔
    ∃ (L : Type u) (_ : Field L) (_ : Algebra K L) (_ : FiniteDimensional K L),
      (pullback.snd f (Spec.map (CommRingCat.ofHom (algebraMap K L)))).HasDenseRationalPoints :=
  Iff.rfl

end AlgebraicGeometry.Scheme.Hom
