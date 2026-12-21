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
public import TauCeti.AlgebraicGeometry.AbelianVariety.End.Basic

/-!
# Coleman's endomorphism conjecture

*Reference:* Orr, Skorobogatov and Zarhin, *On uniformity conjectures for abelian
varieties and K3 surfaces*, Introduction and Theorem 3.4.
[arXiv:1809.01440](https://arxiv.org/abs/1809.01440).
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TauCeti.AlgebraicGeometry

namespace ColemanEndomorphism

universe u

/-- For fixed dimension $g$ and number-field degree $d$, only finitely many geometric
endomorphism rings occur, up to ring isomorphism. `Skeleton RingCat` identifies
isomorphic rings. -/
@[category research open, AMS 11 14]
theorem geometric (g d : ℕ) (hg : 0 < g) (hd : 0 < d) :
    ∃ S : Set (Skeleton RingCat.{u}), S.Finite ∧
      ∀ (K : Type u) [Field K] [NumberField K] (A : AbelianVariety K),
        Module.finrank ℚ K = d → A.dim = g →
          toSkeleton (RingCat.of (AbelianVariety.End (A.baseChange (AlgebraicClosure K)))) ∈ S := by
  sorry

/-- The equivalent version counting endomorphisms defined over $K$. -/
@[category research open, AMS 11 14]
theorem arithmetic (g d : ℕ) (hg : 0 < g) (hd : 0 < d) :
    ∃ S : Set (Skeleton RingCat.{u}), S.Finite ∧
      ∀ (K : Type u) [Field K] [NumberField K] (A : AbelianVariety K),
        Module.finrank ℚ K = d → A.dim = g →
          toSkeleton (RingCat.of (AbelianVariety.End A)) ∈ S := by
  sorry

end ColemanEndomorphism
