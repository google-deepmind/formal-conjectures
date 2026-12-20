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
public import FormalConjecturesFrontier.ForTauCeti.AlgebraicGeometry.AbelianVariety.Subvariety

/-!
# Zilber–Pink for abelian varieties

*Reference:* Barroero and Dill, *On the Zilber–Pink conjecture for complex abelian
varieties*, Introduction (Pink's formulation).
[arXiv:1909.01271](https://arxiv.org/pdf/1909.01271).
-/

@[expose] public noncomputable section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open AbelianVariety

namespace ZilberPink

universe u

variable {K : Type u} [Field K] (A : AbelianVariety K)

/-- The union of torsion cosets whose codimension is strictly greater than $d$. -/
def unlikelyLocus (d : ℕ) : Set A.Point :=
  {p | ∃ (B : A.Subvariety) (a : A.Point), IsOfFinAddOrder a ∧
    B.dim + d < A.dim ∧ p ∈ B.coset a}

/-- A subvariety contained in no proper torsion coset has a non-dense intersection
with torsion cosets of codimension greater than its dimension. -/
@[category research open, AMS 11 14]
theorem zilber_pink [IsAlgClosed K] [CharZero K]
    (Z : Set A.toScheme) (hZ : IsClosed Z) (hZi : IsIrreducible Z)
    (d : ℕ) (hd : topologicalKrullDim Z = d)
    (htransverse : ∀ (B : A.Subvariety) (a : A.Point), IsOfFinAddOrder a →
      B.dim < A.dim → ¬ A.pointsIn Z ⊆ B.coset a) :
    closure (Point.toSchemePoint '' (A.pointsIn Z ∩ unlikelyLocus A d)) ≠ Z := by
  sorry

end ZilberPink
