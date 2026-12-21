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
# The Mordell–Lang conjecture

*Reference:* Faltings, *Diophantine approximation on abelian varieties*,
[Annals of Mathematics 133 (1991), pp. 549–576](https://annals.math.princeton.edu/1991/133-3/p04).
For the formulation over algebraically closed fields of characteristic zero, see
[Gao–Ge–Kühne, Introduction](https://web.math.princeton.edu/~tg1476/articles/UML.pdf).
-/

@[expose] public section

open AlgebraicGeometry TauCeti.AlgebraicGeometry
open AbelianVariety

namespace MordellLang

universe u

/-- The intersection of a closed subvariety with a finitely generated subgroup
is a finite union of intersections with cosets contained in the subvariety. -/
@[category research solved, AMS 11 14]
theorem mordell_lang {K : Type u} [Field K] [IsAlgClosed K] [CharZero K]
    (A : AbelianVariety K) (Z : Set A.toScheme) (hZ : IsClosed Z)
    (Γ : AddSubgroup A.Point) (hΓ : Γ.FG) :
    ∃ (n : ℕ) (B : Fin n → A.Subvariety) (a : Fin n → A.Point),
      (∀ i, a i ∈ Γ ∧ (B i).coset (a i) ⊆ A.pointsIn Z) ∧
      A.pointsIn Z ∩ Γ = ⋃ i, (B i).coset (a i) ∩ (Γ : Set A.Point) := by
  sorry

end MordellLang
