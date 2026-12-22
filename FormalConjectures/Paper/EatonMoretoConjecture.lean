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
# Eaton–Moretó conjecture on minimal positive heights of $p$-blocks

Let $G$ be a finite group, $p$ a prime, and $B$ a $p$-block of $G$ with defect group $D \le G$.
For an irreducible complex character $\chi \in \operatorname{Irr}(B)$, its $p$-height is
$$
  h_p(\chi) = \nu_p(\chi(1)) + \nu_p(|D|) - \nu_p(|G|).
$$
By Brauer's Height Zero Conjecture (proved by Malle, Navarro, Schaeffer Fry, and Tiep in 2024),
$B$ contains an irreducible character of positive height if and only if $D$ is non-abelian.
In 2014, C. W. Eaton and A. Moretó conjectured that whenever $D$ is non-abelian, the minimal
positive height $h^*(B) = \min \{ h_p(\chi) \mid \chi \in \operatorname{Irr}(B),\; h_p(\chi) > 0 \}$
depends only on the defect group $D$, and in fact equals
$h^*(D) = \min \{ \nu_p(\psi(1)) \mid \psi \in \operatorname{Irr}(D),\; \nu_p(\psi(1)) > 0 \}$.

As in `FormalConjectures.Wikipedia.BrauerKBConjecture`, we formalize $p$-blocks via Osima's
idempotent criterion and defect groups via Brauer's defect-class characterization (Isaacs 1976,
Chapter 15).

*References:*
- C. W. Eaton and A. Moretó, *Extending Brauer's Height Zero Conjecture to blocks with
  nonabelian defect groups*, Int. Math. Res. Not. IMRN **2014**, no. 20, 5581–5601.
- G. Malle, G. Navarro, A. A. Schaeffer Fry, and P. H. Tiep, *Brauer's Height Zero Conjecture*,
  Ann. of Math. (2) **200** (2024), no. 2, 557–608.
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Ch. 15.
-/

@[expose] public section

namespace EatonMoretoConjecture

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
$D \le G$ of a $p$-block $B$: $D$ is a Sylow $p$-subgroup of $C_G(x)$ for an element $x \in G$
whose conjugacy class is a defect class for $B$. -/
def IsDefectGroup {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ ∃ x : G,
    ¬ InLocalMaxIdeal P (blockIdempotentCoeff B x) ∧
    (∃ χ ∈ B, ¬ InLocalMaxIdeal P (centralCharVal χ x)) ∧
    D ≤ Subgroup.centralizer {x} ∧
    ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ Subgroup.centralizer {x} → Q = D

/-- The degree $\chi(1)$ of a complex character, extracted as a natural number via
`Nat.floor (χ 1).re`. -/
noncomputable def charDeg {G : Type*} [Group G] (χ : G → ℂ) : ℕ :=
  Nat.floor (χ 1).re

open scoped Classical in
/-- The $p$-height $h_p(\chi) = \nu_p(\chi(1)) + \nu_p(|D|) - \nu_p(|G|)$ of a character $\chi$
in a $p$-block of $G$ with defect group $D$. -/
noncomputable def charHeight (p : ℕ) {G : Type*} [Group G] [Fintype G]
    (D : Subgroup G) (χ : G → ℂ) : ℕ :=
  padicValNat p (charDeg χ) + padicValNat p (Fintype.card D) - padicValNat p (Fintype.card G)

/-- The minimal positive height $h^*(B) = \min \{ h_p(\chi) > 0 \mid \chi \in B \}$ of a $p$-block
$B$ with defect group $D$. -/
noncomputable def minPosBlockHeight (p : ℕ) {G : Type*} [Group G] [Fintype G]
    (B : Finset (G → ℂ)) (D : Subgroup G) : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∃ χ ∈ B, charHeight p D χ = h}

/-- The minimal positive height $h^*(D) = \min \{ \nu_p(\psi(1)) > 0 \mid \psi \in
\operatorname{Irr}(D) \}$ of a finite $p$-group $D$. -/
noncomputable def minPosGroupHeight (p : ℕ) (D : Type*) [Group D] [Fintype D] : ℕ :=
  sInf {h : ℕ | 0 < h ∧ ∃ ψ : D → ℂ, IsIrrCharacter D ψ ∧ padicValNat p (charDeg ψ) = h}

/-- For the character of a representation on `Fin d → ℂ`, `charDeg ρ.character = d`. -/
@[category API, AMS 20]
theorem charDeg_character {G : Type*} [Group G] {d : ℕ}
    (ρ : Representation ℂ G (Fin d → ℂ)) :
    charDeg ρ.character = d := by
  unfold charDeg Representation.character
  simp

/-- When the defect group is the whole group $D = G$, the $p$-height simplifies to
$\nu_p(\chi(1))$. -/
@[category API, AMS 20]
theorem charHeight_top (p : ℕ) {G : Type*} [Group G] [Fintype G] (χ : G → ℂ) :
    charHeight p (⊤ : Subgroup G) χ = padicValNat p (charDeg χ) := by
  classical
  unfold charHeight
  have hcard : Fintype.card (⊤ : Subgroup G) = Fintype.card G := by
    exact Fintype.card_congr Subgroup.topEquiv.toEquiv
  rw [hcard, Nat.add_sub_cancel]

/-- An empty set of characters is never a $p$-block. -/
@[category test, AMS 20]
theorem not_isPBlock_empty (p : ℕ) (P : Ideal AlgIntRing) :
    ¬ IsPBlock p P (∅ : Finset (PUnit → ℂ)) := by
  rintro ⟨_, _, _, hne, _⟩
  simp at hne

/-- An empty set of characters admits no defect subgroup. -/
@[category test, AMS 20]
theorem not_isDefectGroup_empty (p : ℕ) (P : Ideal AlgIntRing) (D : Subgroup PUnit) :
    ¬ IsDefectGroup p P ∅ D := by
  rintro ⟨_, _, _, ⟨χ, hχ, _⟩, _⟩
  simp at hχ

/-- An empty set of characters has `minPosBlockHeight = 0`. -/
@[category test, AMS 20]
theorem minPosBlockHeight_empty (p : ℕ) {G : Type*} [Group G] [Fintype G] (D : Subgroup G) :
    minPosBlockHeight p (∅ : Finset (G → ℂ)) D = 0 := by
  unfold minPosBlockHeight
  simp

/-- **Eaton–Moretó conjecture** (2014): For every finite group $G$, prime $p$, and $p$-block $B$
of $G$ with non-abelian defect group $D$, the minimal positive height of $B$ equals the minimal
positive height of $D$:
$$
  h^*(B) = h^*(D).
$$ -/
@[category research open, AMS 20]
theorem eaton_moreto_conjecture
    (G : Type*) [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D)
    (hNonAb : ∃ x y : D, x * y ≠ y * x) :
    letI : Fintype D := Fintype.ofFinite D
    minPosBlockHeight p B D = minPosGroupHeight p D := by
  sorry

end EatonMoretoConjecture
