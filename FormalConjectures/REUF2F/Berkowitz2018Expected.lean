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
# Expected Chromatic Number of Random Subgraphs

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Ross Berkowitz, Pat Devlin, Catherine Lee, Henry Reichard, and David Townley.
Origin: [Yale SUMRY 2018](https://sumry.yale.edu/past-projects).
Reference: R. Berkowitz, P. Devlin, C. Lee, H. Reichard, and D. Townley, *Expected chromatic
number of random subgraphs*, preprint (2018), 14 pp.; arXiv:1811.02018v1.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Berkowitz2018Expected
/-- **Conjecture 2**. Among finite simple graphs of chromatic number `n`, the complete graph on
`n` vertices minimizes the expected chromatic number after independent edge retention with
probability at most one half.

All vertices are retained, both probability endpoints are included, and no uniqueness is
asserted. -/
@[category research open, AMS 5 60]
theorem conjecture_2 {V : Type*} [Finite V] (G : SimpleGraph V) (n : ℕ)
    (hn : G.chromaticNumber = n) (p : unitInterval) (hp : (p : ℝ) ≤ 1 / 2) :
    ∫ E : Set (Sym2 V), ((SimpleGraph.fromEdgeSet E).chromaticNumber.toNat : ℝ)
        ∂(ProbabilityTheory.setBernoulli G.edgeSet p) ≥
      ∫ E : Set (Sym2 (Fin n)), ((SimpleGraph.fromEdgeSet E).chromaticNumber.toNat : ℝ)
        ∂(ProbabilityTheory.setBernoulli
          (SimpleGraph.edgeSet (⊤ : SimpleGraph (Fin n))) p) := by
  sorry

end REUF2F.Berkowitz2018Expected
