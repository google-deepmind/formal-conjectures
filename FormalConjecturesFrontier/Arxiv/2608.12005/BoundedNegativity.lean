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
public import TauCeti.AlgebraicGeometry.Chow.SurfaceIntersection.Basic
public import TauCeti.AlgebraicGeometry.CartierDivisor.Excision
public import TauCeti.AlgebraicGeometry.Morphisms.Smooth.Regular
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic
public import TauCeti.RingTheory.RegularLocalRing.UniqueFactorization

/-!
# Bounded negativity

*Reference:* Sichen Li, *Smooth projective surfaces with bounded cohomology property II*,
Conjecture 1.1. [arXiv:2608.12005](https://arxiv.org/pdf/2608.12005).
-/

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace BoundedNegativity

variable (X : Scheme) [X.Over (Spec (.of ℂ))] [Smooth (X ↘ Spec (.of ℂ))]

local instance : IsLocallyNoetherian X :=
  LocallyOfFiniteType.isLocallyNoetherian (X ↘ Spec (.of ℂ))

local instance : ∀ x : X, IsRegularLocalRing (X.presheaf.stalk x) :=
  isRegularLocalRing_stalk_of_smooth (X ↘ Spec (.of ℂ))

/-- On each smooth integral projective complex surface, the self-intersections of integral
curves are bounded below by a constant depending only on the surface. -/
@[category research open, AMS 14]
theorem bounded_negativity [X.IsProjectiveOver ℂ] [IsIntegral X]
    (hdim : topologicalKrullDim X = 2) :
    ∃ b : ℕ, ∀ C : CodimensionOnePoint X,
      -(b : ℤ) ≤ Chow.classIntersectionNumber ℂ X
        (LineBundleClass.primeDivisorClass C) (LineBundleClass.primeDivisorClass C) := by
  sorry

end BoundedNegativity
