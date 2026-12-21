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
# The Manin–Mumford conjecture

*Reference:* Raynaud, *Sous-variétés d'une variété abélienne et points de torsion*,
Arithmetic and Geometry I (1983), pp. 327–352.
The dense-torsion formulation is recalled in
[Barroero–Dill, Introduction](https://arxiv.org/pdf/1909.01271).
-/

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open AbelianVariety

namespace ManinMumford

universe u

/-- An irreducible closed subvariety with Zariski-dense torsion points is a torsion
translate of an abelian subvariety. This is Raynaud's theorem. -/
@[category research solved, AMS 11 14]
theorem manin_mumford {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (A : AbelianVariety K) (Z : Set A.toScheme) (hZ : IsClosed Z)
    (hZi : IsIrreducible Z)
    (hT : closure (Point.toSchemePoint ''
      (A.pointsIn Z ∩ (AddCommGroup.torsion A.Point : Set A.Point))) = Z) :
    ∃ (B : A.Subvariety) (a : A.Point), IsOfFinAddOrder a ∧
      A.pointsIn Z = B.coset a := by
  sorry

end ManinMumford
