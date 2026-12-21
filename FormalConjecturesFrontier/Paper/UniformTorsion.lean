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
public import FormalConjecturesFrontier.ForTauCeti.AlgebraicGeometry.AbelianVariety.Points

/-!
# Uniform boundedness of rational torsion

*Reference:* Gao and Gu, *Uniformity in rational torsion and small points on abelian
varieties*, Conjecture 1.1 and the following paragraph.
[arXiv:2608.22285](https://arxiv.org/abs/2608.22285).
-/

@[expose] public section

open TauCeti.AlgebraicGeometry

namespace UniformTorsion

universe u

/-- The size of $A(K)_{\mathrm{tors}}$ is bounded in terms of $\dim A$ and $[K:\mathbb Q]$.
The extended cardinality also requires the torsion subgroup to be finite. -/
@[category research open, AMS 11 14]
theorem uniform_boundedness (g d : ℕ) (hg : 0 < g) (hd : 0 < d) :
    ∃ B : ℕ, ∀ (K : Type u) [Field K] [NumberField K] (A : AbelianVariety K),
      Module.finrank ℚ K = d → A.dim = g →
        (AddCommGroup.torsion A.Point : Set A.Point).encard ≤ B := by
  sorry

end UniformTorsion
