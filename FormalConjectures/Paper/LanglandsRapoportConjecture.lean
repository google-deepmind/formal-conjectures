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
# The Langlands–Rapoport conjecture

Let $(G, X)$ be a Shimura datum with reflex field $E$, and let $p$ be a prime of hyperspecial
reduction. The Langlands–Rapoport conjecture describes the $\overline{\mathbb{F}}_p$-points of the
canonical integral model, equivariantly for the prime-to-$p$ Hecke action and for Frobenius, as a
disjoint union over admissible morphisms from the pseudomotivic gerb. Each summand is the quotient
of a product of a $p$-adic affine Deligne–Lusztig set and a prime-to-$p$ adelic set by the
automorphism group of the admissible morphism.

The conjecture is known for PEL types A and C. For Shimura varieties of abelian type at
hyperspecial level, Kisin and Kisin–Shin–Zhu prove the weaker Langlands–Rapoport–$\tau$ statement.
In the November 2026 revision, the $\tau$-obstruction persists for $\mathrm{GSp}_{2g}$ when
$g > 1$ without extra hypotheses. The untwisted conjecture for general Shimura varieties remains
open.

*References:*
- [LR87] R. P. Langlands and M. Rapoport, *Shimuravarietäten und Gerben*, J. Reine Angew. Math.
  **378** (1987), 113–220.
- [Ko92] R. E. Kottwitz, *Points on some Shimura varieties over finite fields*, J. Amer. Math.
  Soc. **5** (1992), 373–444.
- [Ki17] M. Kisin, *Mod $p$ points on Shimura varieties of abelian type*, J. Amer. Math. Soc.
  **30** (2017), 819–914.
- [KSZ26] M. Kisin, S. W. Shin and Y. Zhu, *The stable trace formula for Shimura varieties of
  abelian type*, 2026. arXiv:2110.05381v2.
-/

@[expose] public section

namespace LanglandsRapoportConjecture

/-- A set with a prime-to-$p$ Hecke action and a commuting Frobenius endomorphism. -/
structure HeckeFrobeniusSet (H : Type*) [Monoid H] where
  /-- The underlying set. -/
  Carrier : Type
  [mulAction : MulAction H Carrier]
  /-- The Frobenius endomorphism. -/
  frob : Carrier → Carrier
  frob_smul : ∀ (h : H) (x : Carrier), frob (h • x) = h • frob x

attribute [instance] HeckeFrobeniusSet.mulAction

/-- A bijection preserving the Hecke action and Frobenius. -/
structure HeckeFrobeniusEquiv {H : Type*} [Monoid H]
    (A B : HeckeFrobeniusSet H) where
  toEquiv : A.Carrier ≃ B.Carrier
  map_smul : ∀ (h : H) (x : A.Carrier), toEquiv (h • x) = h • toEquiv x
  map_frob : ∀ x : A.Carrier, toEquiv (A.frob x) = B.frob (toEquiv x)

/-- Data of one admissible morphism: the automorphism group, the $p$-adic and prime-to-$p$ sets,
and the commuting actions. -/
structure AdmissibleMorphismData (H : Type*) [Monoid H] where
  /-- Equivalence classes of admissible morphisms. -/
  Admissible : Type
  /-- The automorphism group of an admissible morphism. -/
  I : Admissible → Type
  [groupI : ∀ φ, Group (I φ)]
  /-- The $p$-adic affine Deligne–Lusztig set. -/
  Xp : Admissible → Type
  /-- The prime-to-$p$ adelic set. -/
  XpAway : Admissible → Type
  [mulActionI : ∀ φ, MulAction (I φ) (Xp φ × XpAway φ)]
  [mulActionH : ∀ φ, MulAction H (XpAway φ)]
  /-- Frobenius on the $p$-adic set. -/
  frobP : ∀ φ, Xp φ → Xp φ
  hecke_comm : ∀ φ (i : I φ) (h : H) (x : Xp φ) (y : XpAway φ),
    i • (x, h • y) = ((i • (x, y)).1, h • (i • (x, y)).2)
  frob_comm : ∀ φ (i : I φ) (x : Xp φ) (y : XpAway φ),
    i • (frobP φ x, y) = (frobP φ (i • (x, y)).1, (i • (x, y)).2)

attribute [instance] AdmissibleMorphismData.groupI AdmissibleMorphismData.mulActionI
  AdmissibleMorphismData.mulActionH

variable {H : Type*} [Monoid H]

/-- The Hecke action on the product $X_p(\phi) \times X^p(\phi)$. -/
def heckeOnProduct (A : AdmissibleMorphismData H) (φ : A.Admissible) (h : H)
    (p : A.Xp φ × A.XpAway φ) : A.Xp φ × A.XpAway φ :=
  (p.1, h • p.2)

/-- Frobenius on the product $X_p(\phi) \times X^p(\phi)$. -/
def frobOnProduct (A : AdmissibleMorphismData H) (φ : A.Admissible)
    (p : A.Xp φ × A.XpAway φ) : A.Xp φ × A.XpAway φ :=
  (A.frobP φ p.1, p.2)

/-- An equivariant self-map descends to the quotient by the orbit relation. -/
def quotientMap {G X : Type*} [Group G] [MulAction G X] (f : X → X)
    (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) :
    MulAction.orbitRel.Quotient G X → MulAction.orbitRel.Quotient G X :=
  Quotient.map f fun a b hab => by
    change a ∈ MulAction.orbit G b at hab
    change f a ∈ MulAction.orbit G (f b)
    obtain ⟨g, rfl⟩ := MulAction.mem_orbit_iff.mp hab
    exact MulAction.mem_orbit_iff.mpr ⟨g, (hf g b).symm⟩

/-- The isogeny class set attached to an admissible morphism. -/
def IsogenyClassSet (A : AdmissibleMorphismData H) (φ : A.Admissible) : Type :=
  MulAction.orbitRel.Quotient (A.I φ) (A.Xp φ × A.XpAway φ)

/-- The Hecke action on an isogeny class set. -/
def heckeOnClass (A : AdmissibleMorphismData H) (φ : A.Admissible) (h : H) :
    IsogenyClassSet A φ → IsogenyClassSet A φ :=
  quotientMap (heckeOnProduct A φ h) fun i p => by
    simpa [heckeOnProduct] using (A.hecke_comm φ i h p.1 p.2).symm

/-- Frobenius on an isogeny class set. -/
def frobOnClass (A : AdmissibleMorphismData H) (φ : A.Admissible) :
    IsogenyClassSet A φ → IsogenyClassSet A φ :=
  quotientMap (frobOnProduct A φ) fun i p => by
    simpa [frobOnProduct] using (A.frob_comm φ i p.1 p.2).symm

@[category API, AMS 11 14, simp] theorem heckeOnClass_mk (A : AdmissibleMorphismData H)
    (φ : A.Admissible) (h : H) (p : A.Xp φ × A.XpAway φ) :
    heckeOnClass A φ h (Quotient.mk _ p) = Quotient.mk _ (heckeOnProduct A φ h p) :=
  rfl

@[category API, AMS 11 14, simp] theorem frobOnClass_mk (A : AdmissibleMorphismData H)
    (φ : A.Admissible) (p : A.Xp φ × A.XpAway φ) :
    frobOnClass A φ (Quotient.mk _ p) = Quotient.mk _ (frobOnProduct A φ p) :=
  rfl

/-- The Langlands–Rapoport model, as a disjoint union of isogeny class sets. -/
def LRCarrier (A : AdmissibleMorphismData H) : Type :=
  Σ φ : A.Admissible, IsogenyClassSet A φ

/-- The Hecke action on the Langlands–Rapoport model. -/
instance lrMulAction (A : AdmissibleMorphismData H) : MulAction H (LRCarrier A) where
  smul h x := ⟨x.1, heckeOnClass A x.1 h x.2⟩
  one_smul x := by
    rcases x with ⟨φ, q⟩
    refine Sigma.ext rfl ?_
    induction q using Quotient.inductionOn with
    | h p =>
      change heckeOnClass A φ 1 (Quotient.mk _ p) ≍ Quotient.mk _ p
      simp [heckeOnProduct]
      rfl
  mul_smul h₁ h₂ x := by
    rcases x with ⟨φ, q⟩
    refine Sigma.ext rfl ?_
    induction q using Quotient.inductionOn with
    | h p =>
      change heckeOnClass A φ (h₁ * h₂) (Quotient.mk _ p) ≍
        heckeOnClass A φ h₁ (heckeOnClass A φ h₂ (Quotient.mk _ p))
      simp [heckeOnProduct, mul_smul]
      rfl

/-- Frobenius on the Langlands–Rapoport model. -/
def lrFrob (A : AdmissibleMorphismData H) : LRCarrier A → LRCarrier A
  | ⟨φ, q⟩ => ⟨φ, frobOnClass A φ q⟩

/-- The Langlands–Rapoport model as a Hecke–Frobenius set. -/
def lrModel (A : AdmissibleMorphismData H) : HeckeFrobeniusSet H where
  Carrier := LRCarrier A
  frob := lrFrob A
  frob_smul h x := by
    rcases x with ⟨φ, q⟩
    refine Sigma.ext rfl ?_
    induction q using Quotient.inductionOn with
    | h p =>
      change frobOnClass A φ (heckeOnClass A φ h (Quotient.mk _ p)) ≍
        heckeOnClass A φ h (frobOnClass A φ (Quotient.mk _ p))
      simp [heckeOnProduct, frobOnProduct]
      rfl

/-- Mod-$p$ points of a Shimura integral model, together with the admissible morphisms that are
predicted to describe them. -/
structure ShimuraModPData where
  /-- The prime-to-$p$ Hecke monoid. -/
  H : Type
  [monoidH : Monoid H]
  /-- The set of mod-$p$ points. -/
  modPPoints : HeckeFrobeniusSet H
  /-- The admissible morphisms and their isogeny data. -/
  admissible : AdmissibleMorphismData H

attribute [instance] ShimuraModPData.monoidH

/-- The Langlands–Rapoport model attached to mod-$p$ Shimura data. -/
def ShimuraModPData.lrModel (S : ShimuraModPData) : HeckeFrobeniusSet S.H :=
  LanglandsRapoportConjecture.lrModel S.admissible

/-- The Langlands–Rapoport condition: mod-$p$ points are equivariantly identified with the
Langlands–Rapoport model. -/
def SatisfiesLanglandsRapoport (S : ShimuraModPData) : Prop :=
  Nonempty (HeckeFrobeniusEquiv S.modPPoints S.lrModel)

/-- The identity is a Hecke–Frobenius equivalence. -/
@[category test, AMS 11 14]
def heckeFrobeniusEquiv_refl (A : HeckeFrobeniusSet H) : HeckeFrobeniusEquiv A A where
  toEquiv := Equiv.refl _
  map_smul _ _ := rfl
  map_frob _ := rfl

/-- The inverse of a Hecke–Frobenius equivalence is a Hecke–Frobenius equivalence. -/
@[category test, AMS 11 14]
def heckeFrobeniusEquiv_symm {A B : HeckeFrobeniusSet H}
    (e : HeckeFrobeniusEquiv A B) : HeckeFrobeniusEquiv B A where
  toEquiv := e.toEquiv.symm
  map_smul h y := by
    apply e.toEquiv.injective
    simp [e.map_smul]
  map_frob y := by
    apply e.toEquiv.injective
    simp [e.map_frob]

/-- The composite of Hecke–Frobenius equivalences is a Hecke–Frobenius equivalence. -/
@[category test, AMS 11 14]
def heckeFrobeniusEquiv_trans {A B C : HeckeFrobeniusSet H}
    (e : HeckeFrobeniusEquiv A B) (f : HeckeFrobeniusEquiv B C) :
    HeckeFrobeniusEquiv A C where
  toEquiv := e.toEquiv.trans f.toEquiv
  map_smul h x := by simp [e.map_smul, f.map_smul]
  map_frob x := by simp [e.map_frob, f.map_frob]

/-- A Hecke–Frobenius equivalence restricts to a bijection of Frobenius fixed points. -/
@[category test, AMS 11 14]
def heckeFrobeniusEquiv_fixedPoints {A B : HeckeFrobeniusSet H}
    (e : HeckeFrobeniusEquiv A B) :
    {x : A.Carrier // A.frob x = x} ≃ {y : B.Carrier // B.frob y = y} where
  toFun x := ⟨e.toEquiv x.1, by
    rw [← e.map_frob, x.2]⟩
  invFun y := ⟨e.toEquiv.symm y.1, by
    apply e.toEquiv.injective
    simp [e.map_frob, y.2]⟩
  left_inv x := by
    ext
    simp
  right_inv y := by
    ext
    simp

/-- A Hecke–Frobenius equivalence commutes with every iterate of Frobenius. -/
@[category test, AMS 11 14]
theorem heckeFrobeniusEquiv_frob_iterate {A B : HeckeFrobeniusSet H}
    (e : HeckeFrobeniusEquiv A B) (n : ℕ) (x : A.Carrier) :
    e.toEquiv (A.frob^[n] x) = B.frob^[n] (e.toEquiv x) := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, Function.iterate_succ_apply, ih, e.map_frob]

/--
The Langlands–Rapoport conjecture. For a Shimura variety with hyperspecial level, the mod-$p$
points are equivariantly identified with the disjoint union, over admissible morphisms, of the
quotients $I_\phi(\mathbb{Q}) \backslash (X_p(\phi) \times X^p(\phi))$.
-/
@[category research open, AMS 11 14]
theorem langlands_rapoport_conjecture (S : ShimuraModPData) :
    SatisfiesLanglandsRapoport S := by
  sorry

end LanglandsRapoportConjecture
