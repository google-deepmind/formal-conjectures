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

public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic

/-!
# The nonsingular Wishart distribution

The real Wishart law is defined by its density with respect to Lebesgue measure on the
independent entries of a symmetric matrix.

* [Genest, Ouimet and Richards, Definition 2.4](https://doi.org/10.1214/24-EJP1222)
-/

@[expose] public section

open MeasureTheory
open scoped BigOperators Matrix

namespace ProbabilityTheory

open scoped Classical in
/-- The real nonsingular Wishart law of degree $\alpha$ and scale $\Sigma$.
It is supported on positive definite matrices, with density proportional to
$(\det X)^{(\alpha-p-1)/2}\exp(-\operatorname{tr}(\Sigma^{-1}X)/2)$
relative to product Lebesgue measure on the upper-triangular entries.
The normalising constant is $2^{\alpha p/2}(\det \Sigma)^{\alpha/2}\Gamma_p(\alpha/2)$,
where $\Gamma_p(a) = \pi^{p(p-1)/4}\prod_{i=0}^{p-1}\Gamma(a-i/2)$.
The measure is zero outside the parameter range $\alpha > p-1$ and positive definite $\Sigma$. -/
noncomputable def nonsingularWishartMeasure {p : ℕ} (α : ℝ)
    (S : Matrix (Fin p) (Fin p) ℝ) : Measure (Matrix (Fin p) (Fin p) ℝ) :=
  if S.PosDef ∧ (p : ℝ) - 1 < α then
    let upperTriangle := {ij : Fin p × Fin p // ij.1 ≤ ij.2}
    let lebesgue := (volume : Measure (upperTriangle → ℝ)).map fun x ↦
      Matrix.of fun i j ↦ x ⟨(min i j, max i j), min_le_max⟩
    let a := α / 2
    let gamma := Real.pi ^ ((p : ℝ) * ((p : ℝ) - 1) / 4) *
      ∏ i : Fin p, Real.Gamma (a - (i.val : ℝ) / 2)
    let normalizer := (2 : ℝ) ^ (α * (p : ℝ) / 2) * S.det ^ a * gamma
    lebesgue.withDensity fun X ↦
      if X.PosDef then
        ENNReal.ofReal (X.det ^ ((α - (p : ℝ) - 1) / 2) *
          Real.exp (-Matrix.trace (S⁻¹ * X) / 2) / normalizer)
      else 0
  else 0

end ProbabilityTheory
