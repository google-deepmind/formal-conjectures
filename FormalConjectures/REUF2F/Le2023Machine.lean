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
# Machine learning optimization algorithms related to gradient descent

Imported verbatim from [cmu-l3/reuF2F](https://github.com/cmu-l3/reuF2F) (MIT License, CMU L3 Lab, [arXiv:2610.27046](https://arxiv.org/abs/2610.27046)).

Author: Minh Le.
Origin: [University of Massachusetts Amherst REU
2023](https://sites.google.com/umass.edu/math-stat-reu/reports-2023).
Reference: M. Le, *Machine learning optimization algorithms related to gradient descent*, UMass
Amherst REU report, August 18, 2023.
-/

@[expose] public section

noncomputable section

namespace REUF2F.Le2023Machine
/-- **Open question** (Section 3, Future Work, p. 17; cf. p. 16). The Nesterov ODE has
inverse-quadratic objective-gap decay under the global Polyak-Lojasiewicz condition and a
globally Lipschitz gradient, without convexity.

The continuous-time reading follows equation (11) and its stated initial data; it is not a
discrete-rate transfer, a sharp exponent, or a uniform convex-case prefactor. Luo-Xiao's
related theorems (2023 Theorem 2.3, Proposition 3.2) assume extra global growth and radial
flatness. -/
@[category research open, AMS 34 49 65]
theorem nesterov_ode_pl_rate
    (d : ℕ) (hd : 0 < d)
    (f : EuclideanSpace ℝ (Fin d) → ℝ)
    (L μ : ℝ) (hL : 0 < L) (hμ : 0 < μ)
    (hf : ContDiff ℝ 1 f)
    (xstar x₀ : EuclideanSpace ℝ (Fin d))
    (hmin : ∀ z, f xstar ≤ f z)
    (hgrad : LipschitzWith (Real.toNNReal L) (gradient f))
    (hPL : ∀ z, f z - f xstar ≤ ‖gradient f z‖ ^ 2 / (2 * μ))
    (X : ℝ → EuclideanSpace ℝ (Fin d))
    (hC1 : ContDiffOn ℝ 1 X (Set.Ici (0 : ℝ)))
    (hC2 : ContDiffOn ℝ 2 X (Set.Ioi (0 : ℝ)))
    (hinit : X 0 = x₀)
    (hvelocity : HasDerivWithinAt X 0 (Set.Ici (0 : ℝ)) 0)
    (hODE : ∀ t > 0,
      deriv (deriv X) t + ((3 : ℝ) / t) • deriv X t +
        gradient f (X t) = 0) :
    ∃ C > 0, ∃ T > 0, ∀ t ≥ T, f (X t) - f xstar ≤ C / t ^ 2 := by
  sorry

end REUF2F.Le2023Machine
