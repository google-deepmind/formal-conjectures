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

public import FormalConjecturesForMathlib.RepresentationTheory.PBlock
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.Algebra.Algebra.ZMod
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.RepresentationTheory.Basic

@[expose] public section

/-!
# Modular reduction and Brauer characters of $p$-blocks

This file provides modular reduction from the localized ring of algebraic integers to
$\overline{\mathbb{F}}_p$, the modular block idempotent in $\overline{\mathbb{F}}_p G$, and
the count $l(B)$ of irreducible Brauer characters in a $p$-block $B$ via isomorphism classes of
simple modules of the block algebra.
-/

open Polynomial

namespace RepresentationTheory

/-- The modular coefficient field $\overline{\mathbb{F}}_p$. -/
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

/-- Every residue class of an algebraic integer is algebraic over $\mathbb{F}_p$. -/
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

/-- A chosen embedding of the residue field of $\mathfrak{P}$ into $\overline{\mathbb{F}}_p$. -/
noncomputable def residueHom (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) :
    (AlgIntRing ⧸ P) →+* ModField p := by
  letI : Field (AlgIntRing ⧸ P) := Ideal.Quotient.field P
  letI : CharP (AlgIntRing ⧸ P) p := residue_charP p P hP hpP
  letI : Algebra (ZMod p) (AlgIntRing ⧸ P) := ZMod.algebra _ p
  letI : Algebra.IsAlgebraic (ZMod p) (AlgIntRing ⧸ P) :=
    ⟨residue_isAlgebraic p P⟩
  exact (IsAlgClosed.lift (R := ZMod p) (S := AlgIntRing ⧸ P) (M := ModField p)).toRingHom

/-- Reduction of a local-ring element to $\overline{\mathbb{F}}_p$. -/
noncomputable def reduceLocal (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P) (z : ℂ) : ModField p :=
  open scoped Classical in
  if h : InLocalRing P z then
    let a := Classical.choose h
    let b := Classical.choose (Classical.choose_spec h)
    residueHom p P hP hpP (Ideal.Quotient.mk P a) *
      (residueHom p P hP hpP (Ideal.Quotient.mk P b))⁻¹
  else 0

/-- The block idempotent $e_B$ in $\overline{\mathbb{F}}_p G$. -/
noncomputable def modularBlockIdempotent {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : MonoidAlgebra (ModField p) G :=
  ∑ g : G, MonoidAlgebra.single g (reduceLocal p P hP hpP (blockIdempotentCoeff B g))

/-- A finite-dimensional representation of $G$ over $\overline{\mathbb{F}}_p$. -/
abbrev ModRep (p : ℕ) [Fact p.Prime] (G : Type*) [Monoid G] :=
  Σ d : ℕ, Representation (ModField p) G (Fin d → ModField p)

/-- Two modular representations are isomorphic when they have equal dimension and an
intertwining linear equivalence. -/
def ModRepEquiv {p : ℕ} [Fact p.Prime] {G : Type*} [Group G]
    (ρ σ : ModRep p G) : Prop :=
  ∃ _h : ρ.1 = σ.1,
    ∃ e : (Fin ρ.1 → ModField p) ≃ₗ[ModField p] (Fin σ.1 → ModField p),
      ∀ (g : G) (v : Fin ρ.1 → ModField p), e (ρ.2 g v) = σ.2 g (e v)

/-- The representation belongs to the block $B$ when it is irreducible and the modular block
idempotent acts as the identity. -/
def BelongsToBlock {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) (ρ : ModRep p G) : Prop :=
  Representation.IsIrreducible ρ.2 ∧
    ρ.2.asAlgebraHom (modularBlockIdempotent p P hP hpP B) = 1

/-- The number $l(B)$ of irreducible Brauer characters in the block $B$, counted as isomorphism
classes of simple modules of the block algebra. -/
noncomputable def numBrauerIrr {G : Type*} [Group G] [Fintype G]
    (p : ℕ) [Fact p.Prime] (P : Ideal AlgIntRing)
    (hP : P.IsMaximal) (hpP : (p : AlgIntRing) ∈ P)
    (B : Finset (G → ℂ)) : ℕ :=
  sInf { n : ℕ | ∃ f : Fin n → ModRep p G,
    (∀ i, BelongsToBlock p P hP hpP B (f i)) ∧
    (∀ ρ, BelongsToBlock p P hP hpP B ρ → ∃ i, ModRepEquiv ρ (f i)) ∧
    ∀ i j, ModRepEquiv (f i) (f j) → i = j }

end RepresentationTheory
