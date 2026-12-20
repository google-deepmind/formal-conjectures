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
public import FormalConjecturesFrontier.ForTauCeti.AlgebraicGeometry.AbelianVariety.Points

/-!
# Abelian subvarieties and their cosets

An abelian subvariety is a categorical subobject whose inclusion is a closed
immersion of schemes. Its rational points form an additive subgroup.

*Reference:* [Barroero–Dill, Introduction](https://arxiv.org/pdf/1909.01271).
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry

namespace TauCeti.AlgebraicGeometry.AbelianVariety

universe u

variable {K : Type u} [Field K] {A : AbelianVariety K}

/-- Abelian subvarieties of $A$, identified up to isomorphism over $A$. -/
abbrev Subvariety (A : AbelianVariety K) :=
  {B : Subobject A // IsClosedImmersion (Hom.toSchemeHom B.arrow)}

namespace Subvariety

/-- The whole abelian variety, viewed as a subvariety of itself. -/
def top (A : AbelianVariety K) : A.Subvariety :=
  ⟨⊤, by
    let f := (⊤ : Subobject A).arrow
    let : IsIso (Hom.toSchemeHom f) := IsIso.mk
      ⟨Hom.toSchemeHom (inv f),
        by rw [← Hom.toSchemeHom_comp, IsIso.hom_inv_id, Hom.toSchemeHom_id],
        by rw [← Hom.toSchemeHom_comp, IsIso.inv_hom_id, Hom.toSchemeHom_id]⟩
    infer_instance⟩

/-- The dimension of an abelian subvariety. -/
abbrev dim (B : A.Subvariety) : WithBot ℕ∞ := (B.1 : AbelianVariety K).dim

/-- The subgroup of rational points of an abelian subvariety. -/
def points (B : A.Subvariety) : AddSubgroup A.Point :=
  (Point.map B.1.arrow).range

@[simp, category API, AMS 14]
lemma points_top (A : AbelianVariety K) : (top A).points = ⊤ := by
  change (Point.map (⊤ : Subobject A).arrow).range = ⊤
  apply AddMonoidHom.range_eq_top.mpr
  intro p
  refine ⟨Point.map (inv (⊤ : Subobject A).arrow) p, ?_⟩
  change Point.map (⊤ : Subobject A).arrow (Point.map (inv (⊤ : Subobject A).arrow) p) = p
  rw [← Point.map_comp, IsIso.inv_hom_id, Point.map_id]

/-- The translate $a+B(K)$ of an abelian subvariety. -/
def coset (B : A.Subvariety) (a : A.Point) : Set A.Point :=
  {p | p - a ∈ B.points}

@[simp, category API, AMS 14]
lemma mem_coset (B : A.Subvariety) (a p : A.Point) :
    p ∈ B.coset a ↔ p - a ∈ B.points := Iff.rfl

@[simp, category API, AMS 14]
lemma coset_zero (B : A.Subvariety) : B.coset 0 = B.points := by
  ext p
  simp

@[simp, category API, AMS 14]
lemma self_mem_coset (B : A.Subvariety) (a : A.Point) : a ∈ B.coset a := by
  simp

end Subvariety

end TauCeti.AlgebraicGeometry.AbelianVariety
