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
# The intermediate regime for two-coordinate polynomial folding

*Reference:* *A Projective-Fiber Obstruction for Two-Coordinate Polynomial Folding*,
working manuscript, 2026.

The reflection construction realizes `HomFold 3 D (2 * D)`, while endpoint alternation at
`3 * D` is excluded for sufficiently large `D`. The intermediate regime `2 * D < n < 3 * D`
remains open. This file states that regime directly without including the long proof of the
projective-fiber obstruction.
-/

@[expose] public section

namespace PolynomialFolding

open scoped BigOperators Polynomial

/--
`HomFold H D n` says that two real coordinate polynomials of degree at most `H`, together
with a homogeneous binary readout of degree `D`, alternate in sign at the points `0, ..., n`.

The strict positivity formulation is equivalent to saying that the evaluation at `t` has sign
`(-1)^t`; it also excludes zero evaluations.
-/
def HomFold (H D n : ℕ) : Prop :=
  ∃ P₁ P₂ : ℝ[X], P₁.natDegree ≤ H ∧ P₂.natDegree ≤ H ∧
    ∃ G : MvPolynomial (Fin 2) ℝ, G.IsHomogeneous D ∧
      ∀ t : ℕ, t ≤ n →
        0 < (-1 : ℝ) ^ t * (MvPolynomial.aeval (fun i ↦ ![P₁, P₂] i) G).eval (t : ℝ)

/--
**Intermediate-regime conjecture.**

For every natural `D` and every natural `n` strictly between `2D` and `3D`, the homogeneous
binary model with coordinate degree at most three cannot alternate in sign at all points
`0, ..., n`.
-/
@[category research open, question, AMS 12 68]
theorem intermediate_regime_conjecture (D n : ℕ) (h_lower : 2 * D < n) (h_upper : n < 3 * D) :
    ¬ HomFold 3 D n := by
  sorry

end PolynomialFolding
