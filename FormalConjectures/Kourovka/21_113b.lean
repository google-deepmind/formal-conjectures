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
# Kourovka Notebook Problem 21.113

by G. Robinson

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 21.113.

- [Ro25] G. R. Robinson, *A generalized character related to the local structure and
  representation theory of a finite group*,
  [arXiv:2505.03976](https://arxiv.org/abs/2505.03976) (2025).
-/

@[expose] public section

namespace Kourovka.«21.113b»

/-- The natural-number-valued class function $Psi_{p,G}$ of $G$ which vanishes on all
$p$-singular elements of $G$ and whose value at each $p$-regular element $x$ of $G$ is the
number of $p$-elements of $C_G(x)$. -/
noncomputable def PsiNat (p : ℕ) (G : Type) [Group G] (x : G) : ℕ :=
  if p ∣ orderOf x then 0
  else Nat.card {y : G // Commute x y ∧ ∃ k : ℕ, orderOf y = p ^ k}

/-- The class function $\Psi_{p,G}$ is a *character* of $G$ if it is the character of some
finite-dimensional complex representation of $G$. -/
def IsCharacterPsi (p : ℕ) (G : Type) [Group G] : Prop :=
  ∃ V : FDRep ℂ G, ∀ x : G, V.character x = (PsiNat p G x : ℂ)

/-- A field $F$ is a *splitting field* for a group $H$ if every simple $F[H]$-module is
absolutely irreducible, i.e., its $F[H]$-endomorphism algebra consists only of scalar
multiplications from $F$. -/
def IsSplittingFieldFor (F : Type*) [Field F] (H : Type*) [Group H] : Prop :=
  ∀ (V : Type) [AddCommGroup V] [Module (MonoidAlgebra F H) V],
    IsSimpleOrder (Submodule (MonoidAlgebra F H) V) →
    ∀ f : V →ₗ[MonoidAlgebra F H] V,
      ∃ c : F, ∀ v : V, f v = (MonoidAlgebra.single (1 : H) c) • v

/-- A complete discrete valuation ring $R$ of characteristic zero forms a $p$-modular splitting
system for $G$ and its subgroups if its field of fractions is a splitting field for $G$ and all
its subgroups, and its residue field $R / J(R)$ has characteristic $p$ and is a splitting field
for $G$ and all its subgroups. -/
def IsPModularSplittingRing (p : ℕ) (G : Type) [Group G] (R : Type) [CommRing R] [IsDomain R]
    (hDVR : IsDiscreteValuationRing R) : Prop :=
  letI : IsDiscreteValuationRing R := hDVR
  CharZero R ∧
  IsAdicComplete (IsLocalRing.maximalIdeal R) R ∧
  CharP (IsLocalRing.ResidueField R) p ∧
  (∀ H : Subgroup G, IsSplittingFieldFor (FractionRing R) H) ∧
  (∀ H : Subgroup G, IsSplittingFieldFor (IsLocalRing.ResidueField R) H)

/-- A finitely generated projective $R[G]$-module $P$ *affords* the class function $Psi_{p,G}$
if for every $x in G$, the trace of the $R$-linear action of $x$ on $P$ equals $Psi_{p,G}(x)$
in $R$. -/
noncomputable def AffordsPsi (p : ℕ) (G : Type) [Group G] (R : Type) [CommRing R]
    (P : Type) [AddCommGroup P] [Module (MonoidAlgebra R G) P] : Prop :=
  letI : Module R P := Module.compHom P (MonoidAlgebra.singleOneRingHom : R →+* MonoidAlgebra R G)
  Module.Projective (MonoidAlgebra R G) P ∧
  Module.Finite (MonoidAlgebra R G) P ∧
  ∀ x : G,
    LinearMap.trace R P
      { toFun := fun v => (MonoidAlgebra.single x (1 : R)) • v
        map_add' := fun v w => smul_add _ v w
        map_smul' := fun r v => by
          simp only [RingHom.id_apply]
          change (MonoidAlgebra.single x (1 : R)) •
              ((MonoidAlgebra.singleOneRingHom : R →+* MonoidAlgebra R G) r • v) =
            (MonoidAlgebra.singleOneRingHom : R →+* MonoidAlgebra R G) r •
              ((MonoidAlgebra.single x (1 : R)) • v)
          rw [show (MonoidAlgebra.singleOneRingHom : R →+* MonoidAlgebra R G) r =
                MonoidAlgebra.single (1 : G) r from rfl,
            smul_smul, smul_smul, MonoidAlgebra.single_mul_single,
            MonoidAlgebra.single_mul_single, mul_one, one_mul, one_mul, mul_one] } =
      (PsiNat p G x : R)

/--
(a) Let $G$ be a finite group and $p$ be a prime. Is $\Psi_{p,G}$ a character of $G$?
-/
@[category research open, question, AMS 20]
theorem kourovka_21_113a :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → IsCharacterPsi p G := by
  sorry

/--
(b) If yes, can $\Psi_{p,G}$ be afforded by a projective $R[G]$-module, where $R$ is a complete
discrete valuation ring of characteristic zero such that the field of fractions of $R$ is a
splitting field for $G$ and its subgroups, and the residue field $R / J(R)$ is a splitting field
of characteristic $p$ for $G$ and its subgroups?

The premise "if yes" refers to part (a): the projective realization is asked only when
$\Psi_{p,G}$ is a character of the given group $G$ at the given prime $p$.
-/
@[category research open, question, AMS 20]
theorem kourovka_21_113b :
    ∀ (G : Type) [Group G] [Finite G] (p : ℕ), p.Prime → IsCharacterPsi p G →
      ∀ (R : Type) [CommRing R] [IsDomain R] (hDVR : IsDiscreteValuationRing R),
        IsPModularSplittingRing p G R hDVR →
        ∃ (P : Type) (_ : AddCommGroup P) (_ : Module (MonoidAlgebra R G) P),
          AffordsPsi p G R P := by
  sorry

end Kourovka.«21.113b»
