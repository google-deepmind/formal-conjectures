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
# Sampling and interpolation of cumulative distribution functions of Cantor sets in [0, 1]

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Authors: Allison Byars, Evan Camrud, Steven N. Harding, Sarah McCarty,
Keith Sullivan, and Eric S. Weber.
Origin: [Iowa State University REU 2019](https://www.mathreu.org/publications).
Reference: A. Byars, E. Camrud, S. N. Harding, S. McCarty, K. Sullivan, and E. S. Weber,
*Sampling and interpolation of cumulative distribution functions of Cantor sets in [0, 1]*,
Demonstr. Math. **54** (2021), 85-109; https://par.nsf.gov/servlets/purl/10314055/10314055.pdf.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Byars2021Sampling
open MeasureTheory ProbabilityTheory
open Finset

/-- **Unnumbered conjecture** (Introduction, p. 2). For each known scale `N ≥ 3`, the minimum
number of fixed nonadaptive samples distinguishing all admissible Cantor CDFs is `⌊N / 2⌋`.

The CDF uses independent uniform allowed digits; empty, singleton and full digit sets are
excluded. -/
@[category research open, AMS 28 41]
theorem minimum_fixed_sampling (N : ℕ) (hN : 3 ≤ N) :
    let F : {D : Finset (Fin N) // 2 ≤ #D ∧ #D < N} → unitInterval → ℝ :=
      fun D x ↦
        cdf ((Measure.infinitePi (fun _ : ℕ ↦
            (PMF.uniformOfFinset D.val (Finset.card_pos.mp (by omega))).toMeasure)).map
          (Real.ofDigits : (ℕ → Fin N) → ℝ)) (x : ℝ)
    (∃ S : Finset unitInterval, #S = N / 2 ∧
      ∀ D E, (∀ x ∈ S, F D x = F E x) → F D = F E) ∧
    (∀ S : Finset unitInterval, #S < N / 2 →
      ∃ D E, F D ≠ F E ∧ ∀ x ∈ S, F D x = F E x) := by
  sorry

end REUF2F.Byars2021Sampling
