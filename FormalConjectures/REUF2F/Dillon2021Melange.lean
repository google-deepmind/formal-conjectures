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
# A melange of diameter Helly-type theorems

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Travis Dillon and Pablo Soberon.
Origin: [NYC Discrete Math REU 2020](https://arxiv.org/pdf/2008.13737v2#page=1).
Reference: T. Dillon and P. Soberon, *A melange of diameter Helly-type theorems*, SIAM J. Discrete
Math. **35** (2021), no. 3, 1615--1627; arXiv:2008.13737v2.
-/

@[expose] public section

namespace REUF2F.Dillon2021Melange
/-- **Conjecture 1.4**. If every colorful intersection of `2 * d` finite families of convex sets
has diameter at least one, one whole color class has diameter at least `c / √d`, with a positive
constant uniform in the dimension.

Extended diameter retains unbounded sets and does not require endpoint attainment. -/
@[category research open, AMS 52]
theorem conjecture_1_4 :
    ∃ c > (0 : ℝ),
      ∀ d > 0, ∀ F : Fin (2 * d) → Finset (Set (EuclideanSpace ℝ (Fin d))),
        (∀ i, ∀ K ∈ F i, Convex ℝ K) →
        (∀ f : Fin (2 * d) → Set (EuclideanSpace ℝ (Fin d)),
          (∀ i, f i ∈ F i) → 1 ≤ Metric.ediam (⋂ i, f i)) →
        ∃ i : Fin (2 * d),
          ENNReal.ofReal (c / √d) ≤
            Metric.ediam (⋂ K ∈ F i, K) := by
  sorry

end REUF2F.Dillon2021Melange
