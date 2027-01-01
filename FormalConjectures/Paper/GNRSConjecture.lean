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

/-!
# The GNRS conjecture

Gupta, Newman, Rabinovich, and Sinclair conjectured that every proper minor-closed family of
finite graphs embeds into $\ell_1$ with distortion bounded by a constant depending only on the family.
The full minor-closed statement remains open. The planar case and the bounded-treewidth case
have been reported as settled: OpenAI, *Planar Graph Metrics Embed into $L_1$ with Constant
Distortion*, 23 September 2026, and the companion report on $L_1$ embeddings of graphs of
bounded treewidth. Those special cases do not settle the general minor-closed conjecture.

*References:*
* A. Gupta, I. Newman, Y. Rabinovich, and A. Sinclair, *Cuts, trees and $\ell_1$-embeddings of
  graphs*, Combinatorica 24 (2004), 233–269.
* OpenAI, *Planar Graph Metrics Embed into $L_1$ with Constant Distortion*, 23 September 2026.
  [paper.pdf](https://github.com/openai/math/blob/main/preprints/Planar-Graph-Metrics-Embed-into-L1-with-Constant-Distortion-September-23-2026/paper.pdf)
-/

@[expose] public section

open scoped BigOperators

namespace GNRSConjecture

/-- The $\ell_1$ distance on a finite-dimensional real coordinate space. -/
def l1Dist {d : ℕ} (x y : Fin d → ℝ) : ℝ :=
  ∑ i, |x i - y i|

/-- A family of finite graphs is minor-closed. -/
def MinorClosed (F : ∀ n, Set (SimpleGraph (Fin n))) : Prop :=
  ∀ ⦃m n : ℕ⦄ (G : SimpleGraph (Fin n)) (H : SimpleGraph (Fin m)),
    G ∈ F n → SimpleGraph.IsMinor H G → H ∈ F m

/-- A map into a finite-dimensional $\ell_1$ space has distortion at most `D`. -/
def HasL1Distortion {V : Type*} (G : SimpleGraph V) (len : V → V → ℝ) (D : ℝ) : Prop :=
  ∃ (d : ℕ) (f : V → Fin d → ℝ),
    ∀ u v, SimpleGraph.weightedDist G len u v ≤ l1Dist (f u) (f v) ∧
      l1Dist (f u) (f v) ≤ D * SimpleGraph.weightedDist G len u v

/--
**The GNRS conjecture.**

Every proper minor-closed family of finite graphs embeds into $\ell_1$ with distortion bounded by
a constant depending only on the family. Here the family is proper: some finite graph is excluded
from it.
-/
@[category research open, AMS 5 51]
theorem gnrs_conjecture (F : ∀ n, Set (SimpleGraph (Fin n))) (hF : MinorClosed F)
    (hproper : ∃ m, ∃ H : SimpleGraph (Fin m), H ∉ F m) :
    ∃ D : ℝ, ∀ (n : ℕ) (G : SimpleGraph (Fin n)), G ∈ F n → G.Connected →
      ∀ len : Fin n → Fin n → ℝ,
        (∀ u v, 0 ≤ len u v) → (∀ u v, len u v = len v u) →
          HasL1Distortion G len D := by
  sorry

/-- The $\ell_1$ distance is nonnegative. -/
@[category test, AMS 5 51]
theorem l1Dist_nonneg {d : ℕ} (x y : Fin d → ℝ) : 0 ≤ l1Dist x y :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

end GNRSConjecture
