/-
Copyright 2027 The Formal Conjectures Authors.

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

/-!
# Distinct Angles and Angle Chains in Three Dimensions

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Ruben Ascoli, Livia Betti, Jacob Lehmann Duke, Xuyan Liu, Wyatt Milgrim,
Steven J. Miller, Eyvindur A. Palsson, Francisco Romero Acosta, and Santiago Velazquez Iannuzzelli.
Origin: [Williams College SMALL REU
2022](https://web.williams.edu/Mathematics/sjmiller/public_html/math/talks/DistingAnglesPresentationYMC2022.pdf).
Reference: R. Ascoli, L. Betti, J. Lehmann Duke, X. Liu, W. Milgrim, S. J. Miller, E. A. Palsson,
F. Romero Acosta, and S. Velazquez Iannuzzelli, *Distinct angles and angle chains in three
dimensions*, Discrete Math. Theor. Comput. Sci. **25** (2023), no. 1, article 2;
doi:10.46298/dmtcs.10037.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Ascoli2023Distinct
open Finset

/-- General position: no three collinear and no four concyclic points (Section 1). In dimension
three, four coplanar points are still allowed. -/
def InGeneralPosition {d : ℕ} (P : Finset (EuclideanSpace ℝ (Fin d))) : Prop :=
  (∀ Q ∈ P.powersetCard 3,
    ¬Collinear ℝ (Q : Set (EuclideanSpace ℝ (Fin d)))) ∧
  (∀ Q ∈ P.powersetCard 4,
    ¬EuclideanGeometry.Concyclic (Q : Set (EuclideanSpace ℝ (Fin d))))

/-- **Conjecture 2.3**. Every sufficiently large configuration in general position
in dimension two or three has quadratically many distinct angles with any chosen
point pinned as an endpoint. -/
@[category research open, AMS 52]
theorem conjecture_2_3 (d : ℕ) (hd : d = 2 ∨ d = 3) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∃ N : ℕ,
      ∀ P : Finset (EuclideanSpace ℝ (Fin d)),
        N ≤ #P → InGeneralPosition P →
        ∀ A ∈ P,
          let a := (#((P.erase A).offDiag.image fun bc ↦
            EuclideanGeometry.angle A bc.1 bc.2) : ℝ)
          c * (#P : ℝ) ^ 2 ≤ a ∧ a ≤ C * (#P : ℝ) ^ 2 := by
  sorry

end REUF2F.Ascoli2023Distinct
