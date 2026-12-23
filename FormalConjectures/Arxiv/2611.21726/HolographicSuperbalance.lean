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
# Superbalance in the six-party holographic entropy cone

Ju and Czech exhibit non-superbalanced facet inequalities beyond subadditivity for seven
named regions, and leave the six-region case open. We use the minimum-cut model of the
static holographic entropy cone.

* X.-X. Ju and B. Czech, [Not All Holographic Entropy Inequalities Are Free of Area Law
  Ultraviolet Divergences](https://arxiv.org/abs/2611.21726),
  Sections III–V and Appendix B, equations (4), (8), (10), and (11), and Lemma L2.
* N. Bao et al., [The holographic entropy cone](https://arxiv.org/abs/1505.07839).
-/

@[expose] public section

namespace HolographicSuperbalance

open BoundaryWeightedGraph

/-- A homogeneous linear inequality valid on every six-party graph entropy vector.
The seven colors represent the six named regions and the purifier. We retain coordinates
for all subsets of colors, with complementary subsets having equal entropy. -/
def IsValidInequality (c : Finset (Fin 7) → ℝ) : Prop :=
  ∀ (n : ℕ) (G : BoundaryWeightedGraph (Fin n) (Fin 7)),
    0 ≤ entropyPairing c G.entropy

/-- Does the six-party static holographic entropy cone have a non-superbalanced facet
beyond subadditivity? In the equivalent witness formulation, a valid inequality has
positive pairing with a Bell pair on distinct colors `a` and `b`, yet is saturated by
a graph with positive mutual information between those colors. -/
@[category research open, question, AMS 5 52 81]
theorem exists_non_superbalanced_facet_witness :
    ∃ (n : ℕ) (G : BoundaryWeightedGraph (Fin n) (Fin 7))
      (a b : Fin 7) (c : Finset (Fin 7) → ℝ),
      a ≠ b ∧ IsValidInequality c ∧
      0 < entropyPairing c (bellEntropy a b) ∧
      entropyPairing c G.entropy = 0 ∧
      0 < mutualInformation G.entropy a b := by
  sorry

end HolographicSuperbalance
