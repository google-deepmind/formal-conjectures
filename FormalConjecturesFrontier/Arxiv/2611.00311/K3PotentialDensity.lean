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
public import TauCeti.AlgebraicGeometry.K3Surface.Basic
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

/-!
# Potential density for K3 surfaces

*Reference:* Ting Gong, *On potential density of rational points on hyperkähler varieties*,
Introduction, the K3 case of Conjecture 1.1.
[arXiv:2611.00311](https://arxiv.org/pdf/2611.00311).
-/

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace K3PotentialDensity

universe u

/-- Every projective K3 surface over a number field acquires Zariski-dense rational points
over some finite extension. Density is measured on the surface after base change. -/
@[category research open, AMS 11 14]
theorem k3_potential_density (K : Type u) [Field K] [NumberField K]
    (X : Scheme.{u}) [X.Over (Spec (.of K))] [X.IsProjectiveOver K]
    (hX : IsK3 K (X ↘ Spec (.of K))) :
    (X ↘ Spec (.of K)).IsPotentiallyDense := by
  sorry

end K3PotentialDensity
