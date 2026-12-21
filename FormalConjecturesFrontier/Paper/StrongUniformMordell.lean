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
public import FormalConjecturesFrontier.ForTauCeti.AlgebraicGeometry.Curve

/-!
# Rank-independent uniform Mordell

*Reference:* Gao, *Recent developments of the uniform Mordell–Lang conjecture*,
Introduction, paragraph (1).
[Survey](https://ziyangjeremygao.github.io/articles/SurveyUnifML.pdf).
-/

@[expose] public section

open TauCeti.AlgebraicGeometry

namespace StrongUniformMordell

universe u

/-- The number of rational points on a genus-$g$ curve is bounded in terms of
$g$ and the degree of the number field, independently of the Jacobian's rank. -/
@[category research open, AMS 11 14]
theorem strong_uniform_mordell (g d : ℕ) (hg : 2 ≤ g) (hd : 0 < d) :
    ∃ B : ℕ, ∀ (K : Type u) [Field K] [NumberField K] (C : SmoothProperCurve K),
      Module.finrank ℚ K = d → C.genus = g → ENat.card C.Point ≤ B := by
  sorry

end StrongUniformMordell
