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
# The Wishart product inequality

* [Genest, Ouimet and Richards, Conjecture 1.1](https://doi.org/10.1214/24-EJP1222)
* [Open Problems in Numerical Linear Algebra, MI-30](https://github.com/ajt60gaibb/OpenProblemsInNLA/tree/main/matrix-inequalities-and-norms/MI-30)
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped BigOperators

namespace GenestOuimetRichards

/-- The expectation of the product of nonnegative real powers of the determinants of
disjoint principal blocks of a real nonsingular Wishart matrix is at least the
product of their expectations. All these expectations are finite. The nonempty
blocks partition the matrix indices.

Proved by [Caius Folkerts, Theorem 1.1](https://doi.org/10.5281/zenodo.24366419). -/
@[category research solved, AMS 15 60 62, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-25-000211&version=1"]
theorem wishart_product_inequality {p d : ℕ} (hp : 0 < p) (hd : 0 < d)
    (α : ℝ) (hα : (p : ℝ) - 1 < α) (S : Matrix (Fin p) (Fin p) ℝ) (hS : S.PosDef)
    (blocks : Fin d → Finset (Fin p)) (hblocks : ∀ i, (blocks i).Nonempty)
    (hpartition : ∀ j : Fin p, ∃! i : Fin d, j ∈ blocks i)
    (ν : Fin d → ℝ) (hν : ∀ i, 0 ≤ ν i) :
    let μ := nonsingularWishartMeasure α S
    let minorPower (i : Fin d) (X : Matrix (Fin p) (Fin p) ℝ) :=
      let inclusion : blocks i → Fin p := Subtype.val
      (X.submatrix inclusion inclusion).det ^ ν i
    (∀ i, Integrable (minorPower i) μ) ∧
      Integrable (fun X ↦ ∏ i, minorPower i X) μ ∧
      (∏ i, ∫ X, minorPower i X ∂μ) ≤ ∫ X, (∏ i, minorPower i X) ∂μ := by
  sorry

end GenestOuimetRichards
