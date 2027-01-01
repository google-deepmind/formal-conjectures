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
# Gauss Sphere Problem with Polynomials

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Fan Zheng.
Origin: [MIT SPUR 2013](https://math.mit.edu/research/undergraduate/spur/past-projects.html).
Reference: F. Zheng, *Gauss Sphere Problem with Polynomials*, arXiv:1312.0108v1 (2013).
-/

@[expose] public section

noncomputable section

namespace REUF2F.Zheng2013Gauss
open MeasureTheory

/-- **Conjecture 1** (arXiv v1, p. 9). The sum of a homogeneous polynomial with zero spherical
mean over the integer points in a ball has error exponent at most its degree plus one, with any
positive loss.

The polynomial summand omitted on the MIT report's p. 9 is included, as in the arXiv version;
the bound is for all real radii and all such polynomials, not only harmonic ones. -/
@[category research open, AMS 11]
theorem conjecture_1 (degree : ℕ) (P : MvPolynomial (Fin 3) ℂ)
    (homogeneous : P.IsHomogeneous degree)
    (mean_zero :
      (∫ x, P.eval (fun i ↦ (x.val i : ℂ))
        ∂(volume : Measure (EuclideanSpace ℝ (Fin 3))).toSphere) = 0) :
    let latticeBall := fun R : ℝ ↦
      ({z ∈ Fintype.piFinset (fun _ : Fin 3 ↦ Finset.Icc (-Int.ceil R) (Int.ceil R)) |
        ‖WithLp.toLp 2 (fun i ↦ (z i : ℝ))‖ ≤ R} : Finset (Fin 3 → ℤ))
    ∀ ε > (0 : ℝ),
      ∃ C > (0 : ℝ), ∃ R₀ ≥ (1 : ℝ),
        ∀ R ≥ R₀,
          ‖∑ z ∈ latticeBall R, P.eval (fun i ↦ (z i : ℂ))‖ ≤
              C * R ^ ((degree : ℝ) + 1 + ε) := by
  sorry

end REUF2F.Zheng2013Gauss
