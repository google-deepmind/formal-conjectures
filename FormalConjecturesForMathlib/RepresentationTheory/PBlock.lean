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

public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Intertwining
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.Ideal.Quotient.Operations
public import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

/-!
# $p$-Blocks and Brauer Characters of Finite Groups

Shared definitions for $p$-block theory of finite groups (Osima's characterization of $p$-blocks,
defect groups, height-zero characters, Brauer correspondents, and modular Brauer character counts).
-/

@[expose] public section

open Polynomial

namespace PBlock

/-- Subring of algebraic integers inside $\mathbb{C}$. -/
def AlgIntRing : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Membership $z \in R_{\mathfrak{P}}$ in the localization of `AlgIntRing` at an ideal
$\mathfrak{P}$. -/
def InLocalRing (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Membership $z \in \mathfrak{P} R_{\mathfrak{P}}$ in the maximal ideal of the localized ring. -/
def InLocalMaxIdeal (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, a ∈ P ∧ b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Congruence modulo $\mathfrak{P} R_{\mathfrak{P}}$. -/
def CongruentMod (P : Ideal AlgIntRing) (z w : ℂ) : Prop :=
  InLocalMaxIdeal P (z - w)

/-- Predicate that $\chi : G \to \mathbb{C}$ is the character of a finite-dimensional irreducible
complex representation of $G$. -/
def IsIrrCharacter (G : Type*) [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

open scoped Classical in
/-- Group-algebra coefficient at $g \in G$ of the central idempotent
$e_B = \sum_{\chi \in B} e_\chi$. -/
noncomputable def blockIdempotentCoeff {G : Type*} [Group G] [Fintype G]
    (B : Finset (G → ℂ)) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ ∈ B, χ 1 * χ g⁻¹

open scoped Classical in
/-- Central character value $\omega_\chi(\hat{x}) = |\operatorname{cl}_G(x)| \chi(x) / \chi(1)$. -/
noncomputable def centralCharVal {G : Type*} [Group G] [Fintype G]
    (χ : G → ℂ) (x : G) : ℂ :=
  ((Finset.univ.filter (fun g : G => IsConj x g)).card : ℂ) * χ x / χ 1

/-- Osima's characterization (Isaacs 1976, Theorem 15.27) of a $p$-block
$B \subseteq \operatorname{Irr}(G)$ relative to a maximal ideal $\mathfrak{P}$ of `AlgIntRing`
containing $p$. -/
def IsPBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) : Prop :=
  p.Prime ∧ P.IsMaximal ∧ (p : AlgIntRing) ∈ P ∧ B.Nonempty ∧
    (∀ χ ∈ B, IsIrrCharacter G χ) ∧
    (∀ g : G, InLocalRing P (blockIdempotentCoeff B g)) ∧
    ∀ B' ⊂ B, B'.Nonempty → ∃ g : G, ¬ InLocalRing P (blockIdempotentCoeff B' g)

/-- Brauer's defect-class characterization (Isaacs 1976, Definition 15.35) of a defect subgroup
$D \le G$ of a $p$-block $B$: $D$ is a Sylow $p$-subgroup of $C_G(x)$ for an element $x \in G$
whose conjugacy class is a defect class for $B$. -/
def IsDefectGroup {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ ∃ x : G,
    ¬ InLocalMaxIdeal P (blockIdempotentCoeff B x) ∧
    (∃ χ ∈ B, ¬ InLocalMaxIdeal P (centralCharVal χ x)) ∧
    D ≤ Subgroup.centralizer {x} ∧
    ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ Subgroup.centralizer {x} → Q = D

/-- Height zero: $v_p(\chi(1)) = v_p(|G|) - v_p(|D|)$. -/
def IsHeightZero {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (χ : G → ℂ) : Prop :=
  ∃ d : ℕ, χ 1 = d ∧
    d.factorization p = (Fintype.card G).factorization p - (Nat.card D).factorization p

open scoped Classical in
/-- The height-zero characters in a block. -/
noncomputable def heightZeroCharacters {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (B : Finset (G → ℂ)) : Finset (G → ℂ) :=
  B.filter (IsHeightZero p D)

open scoped Classical in
/-- The Brauer correspondent of a block in the normalizer of a defect group. -/
def IsBrauerCorrespondent {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (b : Finset (Subgroup.normalizer (D : Set G) → ℂ)) : Prop :=
  let N := Subgroup.normalizer (D : Set G)
  letI : Fintype N := Fintype.ofFinite N
  IsPBlock p P b ∧
    IsDefectGroup p P b (D.subgroupOf N) ∧
    ∀ n : N,
      CongruentMod P (blockIdempotentCoeff b n)
        (if (n : G) ∈ Subgroup.centralizer (D : Set G) then blockIdempotentCoeff B n else 0)

/-- An algebraically closed field of characteristic $p$. -/
abbrev ModField (p : ℕ) [Fact p.Prime] := AlgebraicClosure (ZMod p)

/-- The residue field of a maximal ideal containing $p$ has characteristic $p$. -/
lemma residue_charP (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) :
    CharP (AlgIntRing ⧸ P) p := by
  refine ⟨fun n => ?_⟩
  constructor
  · intro hn
    have hnP : (n : AlgIntRing) ∈ P := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mp hn
    by_cases hdiv : p ∣ n
    · exact hdiv
    · have hcop : Nat.Coprime n p := ((Nat.Prime.coprime_iff_not_dvd Fact.out).2 hdiv).symm
      obtain ⟨a, b, hab⟩ := hcop.isCoprime
      have h1 : (1 : AlgIntRing) ∈ P := by
        have : (a : AlgIntRing) * n + (b : AlgIntRing) * p = 1 := by
          exact_mod_cast hab
        rw [← this]
        exact P.add_mem (P.mul_mem_left _ hnP) (P.mul_mem_left _ hpP)
      exact (hP.ne_top ((Ideal.eq_top_iff_one P).mpr h1)).elim
  · intro hdiv
    obtain ⟨k, rfl⟩ := hdiv
    have hp0 : ((p : ℕ) : AlgIntRing ⧸ P) = 0 := by
      simpa using (Ideal.Quotient.eq_zero_iff_mem (I := P)).mpr hpP
    simp [hp0]

/-- Residue classes of algebraic integers are algebraic over $\mathbb{F}_p$. -/
lemma residue_isAlgebraic (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    [CharP (AlgIntRing ⧸ P) p] (x : AlgIntRing ⧸ P) :
    let : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
    IsAlgebraic (ZMod p) x := by
  let : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
  obtain ⟨a, rfl⟩ := Ideal.Quotient.mk_surjective x
  have ha : IsIntegral ℤ (a : ℂ) := a.property
  obtain ⟨f, hfmon, hfeval⟩ := ha
  refine ⟨f.map (Int.castRingHom (ZMod p)), (hfmon.map _).ne_zero, ?_⟩
  have hC : eval₂ (algebraMap ℤ ℂ) (a : ℂ) f = 0 := hfeval
  have hcompC : (algebraMap AlgIntRing ℂ).comp (algebraMap ℤ AlgIntRing) = algebraMap ℤ ℂ := by
    ext n; simp
  have hA : eval₂ (algebraMap ℤ AlgIntRing) a f = 0 := by
    apply Subtype.val_injective
    change (algebraMap AlgIntRing ℂ) (eval₂ (algebraMap ℤ AlgIntRing) a f) =
      (algebraMap AlgIntRing ℂ) 0
    rw [map_zero, ← hC, ← hcompC]
    exact hom_eval₂ f (algebraMap ℤ AlgIntRing) (algebraMap AlgIntRing ℂ) a
  have hcompQ : (Ideal.Quotient.mk P).comp (algebraMap ℤ AlgIntRing) =
      algebraMap ℤ (AlgIntRing ⧸ P) := by
    ext n; simp
  have hQ : eval₂ (algebraMap ℤ (AlgIntRing ⧸ P)) (Ideal.Quotient.mk P a) f = 0 := by
    rw [← hcompQ, ← hom_eval₂, hA, map_zero]
  have hmap : aeval (Ideal.Quotient.mk P a) (f.map (Int.castRingHom (ZMod p))) =
      eval₂ (algebraMap ℤ (AlgIntRing ⧸ P)) (Ideal.Quotient.mk P a) f := by
    rw [aeval_def, eval₂_map]
    congr 1
    ext n
    simp [algebraMap]
  rw [hmap, hQ]

/-- A chosen embedding of the residue field into an algebraic closure of $\mathbb{F}_p$. -/
noncomputable def residueHom (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) :
    (AlgIntRing ⧸ P) →+* ModField p := by
  letI : Field (AlgIntRing ⧸ P) := Ideal.Quotient.field P
  letI : CharP (AlgIntRing ⧸ P) p := residue_charP p P hP hpP
  letI : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
  letI : Algebra.IsAlgebraic (ZMod p) (AlgIntRing ⧸ P) :=
    ⟨residue_isAlgebraic p P⟩
  exact (IsAlgClosed.lift (R := ZMod p) (S := AlgIntRing ⧸ P) (M := ModField p)).toRingHom

/-- Reduction of a local-ring element to characteristic $p$. -/
noncomputable def reduceLocal (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) (z : ℂ) : ModField p :=
  open scoped Classical in
  if h : InLocalRing P z then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    residueHom p P hP hpP (Ideal.Quotient.mk P a) *
      (residueHom p P hP hpP (Ideal.Quotient.mk P b))⁻¹
  else 0

/-- The block idempotent in characteristic $p$. -/
noncomputable def modularBlockIdempotent {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : MonoidAlgebra (ModField p) G :=
  ∑ g : G, MonoidAlgebra.single g (reduceLocal p P hP hpP (blockIdempotentCoeff B g))

/-- A finite-dimensional representation over an algebraic closure of $\mathbb{F}_p$. -/
abbrev ModRep (p : ℕ) [Fact p.Prime] (G : Type*) [Monoid G] :=
  Σ d : ℕ, Representation (ModField p) G (Fin d → ModField p)

/-- Isomorphism of modular representations, using Mathlib's `Representation.Equiv`. -/
def ModRepEquiv {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (ρ σ : ModRep p G) : Prop :=
  Nonempty (ρ.2.Equiv σ.2)

/-- A simple modular representation belonging to the block. -/
def BelongsToBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) (ρ : ModRep p G) : Prop :=
  Representation.IsIrreducible ρ.2 ∧
    ρ.2.asAlgebraHom (modularBlockIdempotent p P hP hpP B) = 1

/-- The number $\ell(B)$ of irreducible Brauer characters in the block. -/
noncomputable def numBrauerIrr {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : ℕ :=
  sInf { n : ℕ | ∃ f : Fin n → ModRep p G,
    (∀ i, BelongsToBlock p P hP hpP B (f i)) ∧
    (∀ ρ, BelongsToBlock p P hP hpP B ρ → ∃ i, ModRepEquiv ρ (f i)) ∧
    ∀ i j, ModRepEquiv (f i) (f j) → i = j }

end PBlock
