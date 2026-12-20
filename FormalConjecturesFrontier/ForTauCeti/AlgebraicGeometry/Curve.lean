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
public import FormalConjecturesFrontier.ForTauCeti.AlgebraicGeometry.Cohomology

/-!
# Smooth proper curves

The genus is $\dim_K H^1(C,\mathcal O_C)$.

*Reference:* [Stacks Project, The genus of a curve](https://stacks.math.columbia.edu/tag/0BY6).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry

universe u

/-- A smooth proper geometrically integral curve over $K$. -/
structure SmoothProperCurve (K : Type u) [Field K] where
  /-- The scheme over $K$. -/
  toOver : Over (Spec (.of K))
  /-- Smoothness over the base field. -/
  smooth : Smooth toOver.hom
  /-- Properness over the base field. -/
  proper : IsProper toOver.hom
  /-- Geometric integrality excludes extra constant fields and disconnected curves. -/
  geometricallyIntegral : GeometricallyIntegral toOver.hom
  /-- The curve has dimension one. -/
  dimension : topologicalKrullDim toOver.left = 1

namespace SmoothProperCurve

attribute [instance] smooth proper geometricallyIntegral

variable {K : Type u} [Field K]

/-- The underlying scheme of a curve. -/
abbrev toScheme (C : SmoothProperCurve K) := C.toOver.left

/-- The rational points of a curve, as sections of its structural morphism. -/
abbrev Point (C : SmoothProperCurve K) :=
  Over.mk (𝟙 (Spec (.of K))) ⟶ C.toOver

/-- The genus of a smooth proper geometrically integral curve. -/
def genus (C : SmoothProperCurve K) : ℕ :=
  let M : C.toScheme.Modules := SheafOfModules.unit C.toScheme.ringCatSheaf
  letI := Scheme.Modules.cohomologyModule C.toOver.hom M 1
  Module.finrank K (Scheme.Modules.Cohomology M 1)

end SmoothProperCurve

end TauCeti.AlgebraicGeometry
