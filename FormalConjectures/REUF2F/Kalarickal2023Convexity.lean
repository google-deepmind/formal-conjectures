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
# Convexity properties of sections of 1-symmetric bodies and Rademacher sums

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Joseph Kalarickal, David Rotunno, Salil Singh, and Tomasz Tkocz.
Origin: [Carnegie Mellon University SURF
2022](https://www.cmu.edu/math/undergrad/surf-sems-2022.html).
Reference: J. Kalarickal, D. Rotunno, S. Singh, and T. Tkocz, *Convexity properties of sections
of 1-symmetric bodies and Rademacher sums*, Proc. Amer. Math. Soc. Ser. B **12** (2025),
187-196; arXiv:2312.13922v3.
-/

@[expose] public section

namespace REUF2F.Kalarickal2023Convexity
open MeasureTheory

/-- **Unnumbered conjecture** (Section 3.2, final paragraph; arXiv v3, p. 9). The negative
logarithm of negative moments of exponentially weighted sums of independent uniform vectors on
the Euclidean two-sphere is convex, for every exponent between zero and one. -/
@[category research open, AMS 52 60]
theorem negative_moment_log_convexity (n : ℕ) (hn : 0 < n)
    (q : ℝ) (hq : 0 < q) (hq_one : q ≤ 1) :
    ConvexOn ℝ Set.univ (fun t : Fin n → ℝ ↦
      -Real.log (∫ x, ‖∑ i, Real.exp (t i) • (x i).val‖ ^ (-q)
        ∂(Measure.pi (fun _ : Fin n ↦ ProbabilityTheory.cond
          (volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere Set.univ)))) := by
  sorry

end REUF2F.Kalarickal2023Convexity
