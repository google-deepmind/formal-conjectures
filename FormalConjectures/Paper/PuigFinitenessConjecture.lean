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
# Puig's finiteness conjecture

Let $k$ be an algebraically closed field of characteristic $p$ and let $P$ be a finite $p$-group.
An interior $P$-algebra is a $k$-algebra equipped with a homomorphism from $P$ to its group of
units. A source algebra of a block is the interior algebra cut out by a source idempotent.

Puig conjectured that only finitely many isomorphism classes of interior $P$-algebras arise as
source algebras of blocks of finite groups with defect group isomorphic to $P$. The conjecture
implies Donovan's conjecture and remains open in general. It is known for cyclic defect groups and
in several restricted families, including recent work on maximal-defect dihedral $2$-blocks.

*References:*
- [Pui82] L. Puig, *Pointed groups and construction of characters*, Math. Z. **176** (1982),
  265–292.
- [Lin18] M. Linckelmann, *The Block Theory of Finite Group Algebras*, Vol. II, Cambridge
  University Press, 2018, Conjecture 6.4.2.
- [Kul81] B. Külshammer, *On $p$-blocks of $p$-solvable groups*, Comm. Algebra **9** (1981),
  1763–1785.

*AMS classification:* 20C20, 16S34.
-/

@[expose] public section

namespace PuigFinitenessConjecture

/-- An interior $P$-algebra over $k$. -/
structure InteriorPAlgebra (k P : Type) [CommSemiring k] [Monoid P] where
  carrier : Type
  [ring : Ring carrier]
  [algebra : Algebra k carrier]
  toUnits : P →* carrierˣ

attribute [instance] InteriorPAlgebra.ring InteriorPAlgebra.algebra

/-- An isomorphism of interior $P$-algebras. -/
def InteriorIso {k P : Type} [CommSemiring k] [Monoid P]
    (A B : InteriorPAlgebra k P) : Prop :=
  ∃ φ : A.carrier ≃ₐ[k] B.carrier, ∀ x : P, φ (A.toUnits x) = B.toUnits x

/-- The unit of $k[P]$ attached to a group element. -/
noncomputable def groupAlgebraUnit {k P : Type} [CommRing k] [Group P] (g : P) :
    (MonoidAlgebra k P)ˣ where
  val := MonoidAlgebra.single g 1
  inv := MonoidAlgebra.single g⁻¹ 1
  val_inv := by
    rw [MonoidAlgebra.single_mul_single, mul_inv_cancel, mul_one, ← MonoidAlgebra.one_def]
  inv_val := by
    rw [MonoidAlgebra.single_mul_single, inv_mul_cancel, mul_one, ← MonoidAlgebra.one_def]

/-- The canonical interior $P$-algebra structure on $k[P]$. -/
noncomputable def groupAlgebraInterior (k P : Type) [CommRing k] [Group P] :
    InteriorPAlgebra k P where
  carrier := MonoidAlgebra k P
  toUnits :=
    { toFun := groupAlgebraUnit
      map_one' := by
        ext
        simp [groupAlgebraUnit, MonoidAlgebra.one_def]
      map_mul' := by
        intro x y
        ext
        simp [groupAlgebraUnit, MonoidAlgebra.single_mul_single] }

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

/-- A source idempotent is a primitive $D$-fixed idempotent of the block with nonzero Brauer
image. -/
def IsSourceIdempotent {k G : Type} [Field k] [Group G] [Fintype G]
    (b : MonoidAlgebra k G) (D : Subgroup G) (i : MonoidAlgebra k G) : Prop :=
  IsIdempotentElem i ∧ IsFixedBy D i ∧ i * b = i ∧ i ≠ 0 ∧ brauerImage D i ≠ 0 ∧
    ∀ e f : MonoidAlgebra k G,
      IsIdempotentElem e → IsIdempotentElem f → IsFixedBy D e → IsFixedBy D f →
        e * b = e → f * b = f → e * f = 0 → f * e = 0 → e + f = i → e = 0 ∨ f = 0

/-- The corner algebra attached to an idempotent, with its $k$-algebra structure. -/
noncomputable instance cornerAlgebra {k R : Type} [CommSemiring k] [Ring R] [Algebra k R]
    {e : R} (he : IsIdempotentElem e) : Algebra k he.Corner where
  smul c x := ⟨c • x.1, by
    obtain ⟨r, hr⟩ := x.2
    refine ⟨c • r, ?_⟩
    change e * (c • r) * e = c • x.1
    rw [← hr]
    simp [Algebra.smul_def, mul_assoc, Algebra.commutes]⟩
  algebraMap :=
    { toFun := fun c => ⟨algebraMap k R c * e, ⟨algebraMap k R c, by
          change e * algebraMap k R c * e = algebraMap k R c * e
          rw [← Algebra.commutes, mul_assoc, he.eq]⟩⟩
      map_one' := by
        apply Subtype.ext
        change algebraMap k R 1 * e = e
        simp
      map_mul' := by
        intro a b
        apply Subtype.ext
        change algebraMap k R (a * b) * e =
          (algebraMap k R a * e) * (algebraMap k R b * e)
        rw [map_mul]
        symm
        calc
          (algebraMap k R a * e) * (algebraMap k R b * e)
              = algebraMap k R a * (e * algebraMap k R b) * e := by simp [mul_assoc]
          _ = algebraMap k R a * (algebraMap k R b * e) * e := by
            rw [← Algebra.commutes b e]
          _ = algebraMap k R a * algebraMap k R b * (e * e) := by simp [mul_assoc]
          _ = algebraMap k R a * algebraMap k R b * e := by rw [he.eq]
      map_zero' := by
        apply Subtype.ext
        change algebraMap k R 0 * e = 0
        simp
      map_add' := by
        intro a b
        apply Subtype.ext
        change algebraMap k R (a + b) * e =
          algebraMap k R a * e + algebraMap k R b * e
        simp [add_mul] }
  commutes' := by
    intro c x
    apply Subtype.ext
    have hx1 : e * x.1 = x.1 := ((Subsemigroup.mem_corner_iff he).mp x.2).1
    have hx2 : x.1 * e = x.1 := ((Subsemigroup.mem_corner_iff he).mp x.2).2
    change (algebraMap k R c * e) * x.1 = x.1 * (algebraMap k R c * e)
    calc
      (algebraMap k R c * e) * x.1 = algebraMap k R c * x.1 := by rw [mul_assoc, hx1]
      _ = x.1 * algebraMap k R c := Algebra.commutes c x.1
      _ = x.1 * e * algebraMap k R c := by rw [hx2]
      _ = x.1 * (algebraMap k R c * e) := by rw [mul_assoc, Algebra.commutes]
  smul_def' := by
    intro c x
    apply Subtype.ext
    change c • x.1 = (algebraMap k R c * e) * x.1
    have hx : e * x.1 = x.1 := ((Subsemigroup.mem_corner_iff he).mp x.2).1
    rw [mul_assoc, hx, Algebra.smul_def]

/-- An interior $P$-algebra arises as a source algebra if it is isomorphic to the corner cut out
by a source idempotent of a block with defect group isomorphic to $P$. -/
def IsSourceAlgebra {k P : Type} [Field k] [Group P] [Fintype P]
    (p : ℕ) (A : InteriorPAlgebra k P) : Prop :=
  ∃ (G : Type) (_ : Group G) (_ : Fintype G) (b i : MonoidAlgebra k G) (D : Subgroup G)
    (e : P ≃* D) (hi : IsIdempotentElem i),
    IsBlockIdempotent b ∧ IsDefectGroupOf p b D ∧ IsSourceIdempotent b D i ∧
      ∃ φ : A.carrier ≃ₐ[k] hi.Corner,
        ∀ x : P, (φ ((A.toUnits x : A.carrierˣ) : A.carrier)).1 =
          i * MonoidAlgebra.single (e x : G) 1 * i

/-- Interior isomorphism is reflexive. -/
@[category test, AMS 20]
theorem interiorIso_refl {k P : Type} [CommSemiring k] [Monoid P]
    (A : InteriorPAlgebra k P) : InteriorIso A A :=
  ⟨AlgEquiv.refl, fun _ => rfl⟩

/-- Interior isomorphism is symmetric. -/
@[category test, AMS 20]
theorem interiorIso_symm {k P : Type} [CommSemiring k] [Monoid P]
    {A B : InteriorPAlgebra k P} (h : InteriorIso A B) : InteriorIso B A := by
  obtain ⟨φ, hφ⟩ := h
  refine ⟨φ.symm, fun x => ?_⟩
  apply φ.injective
  simp [hφ]

/-- Interior isomorphism is transitive. -/
@[category test, AMS 20]
theorem interiorIso_trans {k P : Type} [CommSemiring k] [Monoid P]
    {A B C : InteriorPAlgebra k P} (hAB : InteriorIso A B) (hBC : InteriorIso B C) :
    InteriorIso A C := by
  obtain ⟨φ, hφ⟩ := hAB
  obtain ⟨ψ, hψ⟩ := hBC
  refine ⟨φ.trans ψ, fun x => ?_⟩
  simp [hφ, hψ]

/-- The group algebra $k[P]$ carries its canonical interior $P$-algebra structure. -/
@[category test, AMS 20]
theorem groupAlgebraInterior_toUnits {k P : Type} [CommRing k] [Group P] (g : P) :
    (((groupAlgebraInterior k P).toUnits g : (groupAlgebraInterior k P).carrierˣ) :
        (groupAlgebraInterior k P).carrier) =
      MonoidAlgebra.single g 1 :=
  rfl

/-- The identity element of $P$ acts as the identity unit of $k[P]$. -/
@[category test, AMS 20]
theorem groupAlgebraInterior_one {k P : Type} [CommRing k] [Group P] :
    (((groupAlgebraInterior k P).toUnits (1 : P) : (groupAlgebraInterior k P).carrierˣ) :
        (groupAlgebraInterior k P).carrier) = 1 := by
  change MonoidAlgebra.single (1 : P) (1 : k) = 1
  exact MonoidAlgebra.one_def.symm

/--
Puig's finiteness conjecture. For every prime $p$, every algebraically closed field $k$ of
characteristic $p$, and every finite $p$-group $P$, only finitely many isomorphism classes of
interior $P$-algebras arise as source algebras of blocks with defect group isomorphic to $P$.
-/
@[category research open, AMS 20]
theorem puig_finiteness_conjecture :
    ∀ (p : ℕ), p.Prime →
      ∀ (k : Type) [Field k] [IsAlgClosed k] [CharP k p]
        (P : Type) [Group P] [Fintype P], IsPGroup p P →
          ∃ (N : ℕ) (As : Fin N → InteriorPAlgebra k P),
            ∀ A : InteriorPAlgebra k P, IsSourceAlgebra p A →
              ∃ j : Fin N, InteriorIso (As j) A := by
  sorry

end PuigFinitenessConjecture
