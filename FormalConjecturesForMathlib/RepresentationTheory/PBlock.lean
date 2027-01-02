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

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.GroupTheory.PGroup
public import Mathlib.RepresentationTheory.Character
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RingTheory.IntegralClosure.Algebra.Basic
public import Mathlib.RingTheory.Int.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Polynomial.IsIntegral
public import Mathlib.RingTheory.Ideal.Maximal

@[expose] public section

/-!
# $p$-blocks and defect groups of finite groups

This file defines $p$-blocks of finite groups via Osima's idempotent criterion and defect groups
via Brauer's defect-class characterization (Isaacs 1976, Chapter 15), together with basic API.
-/

namespace RepresentationTheory

/-- Subring of algebraic integers inside $\mathbb{C}$. -/
def AlgIntRing : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Membership $z \in R_{\mathfrak{P}}$ in the localization of `AlgIntRing` at an ideal
$\mathfrak{P}$. -/
def InLocalRing (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Membership $z \in \mathfrak{P} R_{\mathfrak{P}}$ in the maximal ideal of the localized ring. -/
def InLocalMaxIdeal (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, a ∈ P ∧ b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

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
$D \le G$ of a $p$-block $B$: $D$ is a Sylow $p$-subgroup of $C_G(x)$ for an element $x \in G$ whose
conjugacy class is a defect class for $B$. -/
def IsDefectGroup {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ ∃ x : G,
    ¬ InLocalMaxIdeal P (blockIdempotentCoeff B x) ∧
    (∃ χ ∈ B, ¬ InLocalMaxIdeal P (centralCharVal χ x)) ∧
    D ≤ Subgroup.centralizer {x} ∧
    ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ Subgroup.centralizer {x} → Q = D

/-- Every natural number belongs to `InLocalRing P` for any proper ideal `P ≠ ⊤`. -/
theorem inLocalRing_natCast (P : Ideal AlgIntRing) (hP : P ≠ ⊤) (n : ℕ) :
    InLocalRing P (n : ℂ) :=
  ⟨(n : AlgIntRing), 1, fun h1 => hP ((Ideal.eq_top_iff_one P).mpr h1), by simp⟩

/-- For every prime $p$ there is a maximal ideal of the algebraic integers containing $p$. -/
theorem exists_maximal_containing_prime (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal AlgIntRing, P.IsMaximal ∧ (p : AlgIntRing) ∈ P := by
  have hne : Ideal.span {(p : AlgIntRing)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hbC : (p : ℂ) * (b : ℂ) = 1 := by
      have := congrArg (Subring.subtype AlgIntRing) hb
      simpa using this
    have hinv : (b : ℂ) = (p : ℂ)⁻¹ := eq_inv_of_mul_eq_one_right hbC
    have hint : IsIntegral ℤ ((p : ℚ)⁻¹) := by
      have hbint : IsIntegral ℤ (b : ℂ) := b.2
      rw [hinv] at hbint
      have : algebraMap ℚ ℂ ((p : ℚ)⁻¹) = (p : ℂ)⁻¹ := by simp
      rw [← this] at hbint
      exact isIntegral_algebraMap_iff.mp hbint
    obtain ⟨n, hn⟩ := IsIntegrallyClosed.isIntegral_iff.mp hint
    have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne_zero
    have hq : (n : ℚ) * p = 1 := by
      rw [eq_intCast] at hn
      rw [hn, inv_mul_cancel₀ hp0]
    have hn' : n * p = 1 := by exact_mod_cast hq
    have hu : IsUnit (p : ℤ) := ⟨⟨(p : ℤ), n, by rw [mul_comm]; exact hn', hn'⟩, rfl⟩
    have habs := Int.isUnit_iff_natAbs_eq.mp hu
    simp at habs
    exact hp.ne_one habs
  obtain ⟨P, hPmax, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨P, hPmax, hle (Ideal.subset_span (Set.mem_singleton _))⟩

/-- An empty set of characters is never a $p$-block. -/
theorem not_isPBlock_empty {G : Type*} [Group G] [Fintype G] (p : ℕ) (P : Ideal AlgIntRing) :
    ¬ IsPBlock p P (∅ : Finset (G → ℂ)) := by
  rintro ⟨_, _, _, hne, _⟩
  simp at hne

/-- An empty set of characters admits no defect subgroup. -/
theorem not_isDefectGroup_empty {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (D : Subgroup G) :
    ¬ IsDefectGroup p P ∅ D := by
  rintro ⟨_, _, _, ⟨χ, hχ, _⟩, _⟩
  simp at hχ

/-- The unit `1 : ℂ` does not belong to `InLocalMaxIdeal ⊥`. -/
theorem not_inLocalMaxIdeal_bot_one :
    ¬ InLocalMaxIdeal ⊥ (1 : ℂ) := by
  rintro ⟨a, b, ha, hb, hmul⟩
  rw [Ideal.mem_bot] at ha
  subst ha
  have hb0 : (b : ℂ) = 0 := by simpa using hmul
  exact hb (Ideal.mem_bot.mpr (Subtype.ext hb0))

/-- For the singleton trivial character on `PUnit`, the block idempotent coefficient at `1` equals
`1`. -/
theorem blockIdempotentCoeff_singleton_unit :
    blockIdempotentCoeff ({fun _ : PUnit => (1 : ℂ)} : Finset (PUnit → ℂ)) 1 = 1 := by
  simp [blockIdempotentCoeff]

/-- On `PUnit`, the constant character `1` has central character value `1` at `1`. -/
theorem centralCharVal_punit_one :
    centralCharVal (fun _ : PUnit => (1 : ℂ)) 1 = 1 := by
  simp [centralCharVal]

/-- On `PUnit`, the constant function `1` is an irreducible complex character. -/
theorem isIrrCharacter_punit_one :
    IsIrrCharacter PUnit (fun _ => 1) := by
  let ρ : Representation ℂ PUnit (Fin 1 → ℂ) := 1
  have hbot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤ := by
    intro h
    have hsub := congr_arg Subrepresentation.toSubmodule h
    have hmem : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊤ : Subrepresentation ρ).toSubmodule := trivial
    rw [← hsub] at hmem
    have h0 : (fun _ : Fin 1 => (1 : ℂ)) = 0 := hmem
    exact one_ne_zero (congr_fun h0 0)
  have : Nontrivial (Subrepresentation ρ) := ⟨⊥, ⊤, hbot_ne_top⟩
  refine ⟨1, ρ, ⟨fun W => ?_⟩, ?_⟩
  · by_cases hW : W = ⊥
    · exact Or.inl hW
    · right
      apply Subrepresentation.toSubmodule_injective
      change W.toSubmodule = ⊤
      rw [eq_top_iff]
      have hW' : W.toSubmodule ≠ ⊥ := fun h => hW (Subrepresentation.toSubmodule_injective h)
      obtain ⟨v, hv, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW'
      intro x _
      have hx : x = (x 0 / v 0) • v := by
        ext i; fin_cases i
        exact (div_mul_cancel₀ (x 0) (fun h0 => hv0 (by ext j; fin_cases j; exact h0))).symm
      rw [hx]
      exact W.toSubmodule.smul_mem (x 0 / v 0) hv
  · ext g
    simp [ρ, Representation.character]

end RepresentationTheory
