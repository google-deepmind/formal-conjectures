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
public import TauCeti.AlgebraicGeometry.Modules.Differentials.Forms.Basic
public import TauCeti.AlgebraicGeometry.LineBundle.Ample
public import TauCeti.AlgebraicGeometry.LineBundle.Power
public import TauCeti.AlgebraicGeometry.ProjectiveBundle.VeryAmple
public import TauCeti.AlgebraicGeometry.ProjectiveSpectrum.ProjectiveOver.Basic

/-!
# Fujita's very-ampleness conjecture

*Reference:* Kevin Dao, *Fujita's Very Ampleness Conjecture for Projective Bundles over
Curves*, Conjecture 1.1(ii). [arXiv:2611.09532](https://arxiv.org/pdf/2611.09532).
-/

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace FujitaVeryAmple

/-- If $X$ is a smooth projective complex variety of dimension $n$ and $L$ is ample,
then $\omega_X \otimes L^{\otimes m}$ is very ample for every $m \ge n+2$. -/
@[category research open, AMS 14]
theorem fujita_very_ample (X : Scheme) [X.Over (Spec (.of ℂ))]
    [X.IsProjectiveOver ℂ] [IsIntegral X] (n : ℕ)
    [SmoothOfRelativeDimension n (X ↘ Spec (.of ℂ))]
    (L : InvertibleSheaf X) (hL : (LineBundleClass.mk L).IsAmple)
    (m : ℕ) (hm : n + 2 ≤ m) :
    ProjectiveBundles.IsRelativelyVeryAmple (X ↘ Spec (.of ℂ))
      ((X.canonicalBundle ℂ n).tensorProduct (L.objTensorPow m)) := by
  sorry

end FujitaVeryAmple
