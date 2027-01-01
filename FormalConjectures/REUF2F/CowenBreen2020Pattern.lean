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
# Pattern Problems related to the Arithmetic Kakeya Conjecture

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Charlie Cowen-Breen, Elene Karangozishvili, Narmada Varadarajan, and Thomas Wang.
Origin: [Budapest Semesters in Mathematics](https://www.bsmath.hu/articles.html).
Reference: C. Cowen-Breen, E. Karangozishvili, N. Varadarajan, and T. Wang, *Pattern problems
related to the arithmetic Kakeya conjecture*, preprint (2020), arXiv:2011.07056v1, 30 pp.
-/

@[expose] public section

namespace REUF2F.CowenBreen2020Pattern
open Topology
open Finset

/-- The least cardinality `G'_U(N)` of an integer set containing an affine copy of `U` with each
of `N` distinct integer basepoints and nonzero scaling (Section 2.1). -/
noncomputable def patternCardinality (U : Finset ℚ) (N : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ B : Finset ℤ, ∃ S : Finset ℤ,
    #B = m ∧ #S = N ∧
      ∀ x ∈ S, ∃ r ≠ (0 : ℚ),
        ∀ u ∈ U, ∃ b : ℤ,
          b ∈ B ∧ (b : ℚ) = (x : ℚ) + r * u}

/-- **Conjecture 2.1**. For every increasing chain of positive rational patterns of cardinality
`k`, the limiting logarithmic growth exponents of `G'` tend to one. -/
@[category research open, AMS 11]
theorem conjecture_2_1 (U : ℕ → Finset ℚ) (hU : Monotone U)
    (hcard : ∀ k : ℕ, #(U k) = k)
    (hpos : ∀ k : ℕ, ∀ u ∈ U k, 0 < u) :
    ∃ L : ℕ → ℝ,
      (∀ k > 0,
        Filter.Tendsto
          (fun N : ℕ ↦ Real.log (patternCardinality (U k) N : ℝ) / Real.log (N : ℝ))
          Filter.atTop (𝓝 (L k))) ∧
      Filter.Tendsto L Filter.atTop (𝓝 1) := by
  sorry

end REUF2F.CowenBreen2020Pattern
