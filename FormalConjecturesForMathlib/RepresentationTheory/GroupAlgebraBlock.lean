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

public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.MonoidAlgebra.Basic
public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.GroupTheory.PGroup

@[expose] public section

/-!
# Block idempotents and defect groups in modular group algebras

This file defines conjugation action on a group algebra (`conjAlg`, `IsFixedBy`),
the Brauer image (`brauerImage`), block idempotents (`IsBlockIdempotent`), and defect groups
(`IsDefectGroupOf`) for finite group algebras over a field.
-/

namespace RepresentationTheory

/-- Conjugation of a group-algebra element by $g$. -/
noncomputable def conjAlg {k G : Type} [CommRing k] [Group G] (g : G)
    (x : MonoidAlgebra k G) : MonoidAlgebra k G :=
  MonoidAlgebra.mapDomain (MulAut.conj g) x

/-- The element is fixed by conjugation by every element of $D$. -/
def IsFixedBy {k G : Type} [CommRing k] [Group G] (D : Subgroup G)
    (x : MonoidAlgebra k G) : Prop :=
  ∀ d ∈ D, conjAlg (k := k) d x = x

open Classical in
/-- The Brauer image of a group-algebra element, keeping only centralizer coefficients. -/
noncomputable def brauerImage {k G : Type} [CommRing k] [Group G] [Fintype G]
    (D : Subgroup G) (x : MonoidAlgebra k G) : MonoidAlgebra k G :=
  ∑ g ∈ Finset.univ.filter (fun g : G => g ∈ Subgroup.centralizer (D : Set G)),
    MonoidAlgebra.single g (x.coeff g)

/-- A block idempotent is a nonzero central primitive idempotent. -/
def IsBlockIdempotent {k G : Type} [Field k] [Group G] (b : MonoidAlgebra k G) : Prop :=
  b ∈ Subalgebra.center k (MonoidAlgebra k G) ∧ IsIdempotentElem b ∧ b ≠ 0 ∧
    ∀ e ∈ Subalgebra.center k (MonoidAlgebra k G), IsIdempotentElem e → e * b = e →
      e = 0 ∨ e = b

/-- A defect group is a maximal $p$-subgroup whose Brauer image of the block idempotent is
nonzero. -/
def IsDefectGroupOf {k G : Type} [Field k] [Group G] [Fintype G]
    (p : ℕ) (b : MonoidAlgebra k G) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ IsFixedBy D b ∧ brauerImage D b ≠ 0 ∧
    ∀ Q : Subgroup G, D < Q → IsPGroup p Q → brauerImage Q b = 0

end RepresentationTheory
