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
# Olsson's Conjecture

Let $p$ be a prime, $G$ a finite group, $B$ a $p$-block of $G$ and $D$ a defect group of $B$.
An irreducible character $\chi \in B$ has *height zero* if the $p$-part of its degree $\chi(1)$
equals the $p$-part of $|G : D|$. Write $k_0(B)$ for the number of height zero characters in $B$.

Olsson (1975) conjectured that
$$k_0(B) \le |D : D'|,$$
where $D'$ is the commutator subgroup of $D$. The conjecture has been verified for many classes
of groups and blocks, and it follows from the Alperin–McKay conjecture, but it is open in general.

As in the formalization of Brauer's $k(B)$ conjecture in this repository, $p$-blocks are formalized
via Osima's idempotent criterion and defect groups via Brauer's defect-class characterization
(Isaacs 1976, Chapter 15).

*References:*
- J. B. Olsson, *On 2-blocks with quaternion and quasidihedral defect groups*, J. Algebra
  **36** (1975), 212–241.
- B. Külshammer, *A remark on conjectures in modular representation theory*, Arch. Math.
  **49** (1987), 396–399.
- I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Ch. 15.
- [Wikipedia: Brauer's k(B) conjecture](https://en.wikipedia.org/wiki/Brauer%27s_k%28B%29_conjecture)
-/

@[expose] public section

namespace OlssonConjecture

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



/-- An irreducible character $\chi$ of $G$ has *height zero* in a $p$-block with defect group $D$
if the exponent of $p$ in $\chi(1)$ equals the exponent of $p$ in $|G : D|$. -/
def IsHeightZero {G : Type*} [Group G] [Fintype G] (p : ℕ) (D : Subgroup G) (χ : G → ℂ) : Prop :=
  ∃ n : ℕ, χ 1 = n ∧ n.factorization p = (Nat.card G / Nat.card D).factorization p

open scoped Classical in
/-- The set of height zero characters in a set $B$ of characters. -/
noncomputable def heightZeroCharacters {G : Type*} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (B : Finset (G → ℂ)) : Finset (G → ℂ) :=
  B.filter (IsHeightZero p D)

/-- **Olsson's Conjecture** (1975): For any finite group $G$, prime $p$, $p$-block $B$ of $G$, and
defect group $D$ of $B$, the number $k_0(B)$ of height zero irreducible characters in $B$ is at most
$|D : D'|$, the index of the commutator subgroup of $D$. -/
@[category research open, AMS 20]
theorem olsson_conjecture {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (hB : IsPBlock p P B) (hD : IsDefectGroup p P B D) :
    (heightZeroCharacters p D B).card ≤ (_root_.commutator ↥D).index := by
  sorry


/-- The trivial character of the trivial group. -/
def trivialCharacter : Unit → ℂ := fun _ => (1 : ℂ)

open scoped Classical in
/-- The unique $p$-block of the trivial group. -/
noncomputable def trivialBlock : Finset (Unit → ℂ) := {trivialCharacter}

/-- An empty set of characters is never a $p$-block. -/
@[category test, AMS 20]
theorem not_isPBlock_empty (p : ℕ) (P : Ideal AlgIntRing) :
    ¬ IsPBlock p P (∅ : Finset (Unit → ℂ)) := by
  rintro ⟨_, _, _, hne, _⟩
  simp at hne

/-- For every prime $p$ there is a maximal ideal of the algebraic integers containing $p$. -/
@[category API, AMS 20]
theorem exists_maximal_containing_prime (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal AlgIntRing, P.IsMaximal ∧ (p : AlgIntRing) ∈ P := by
  have hne : Ideal.span {(p : AlgIntRing)} ≠ ⊤ := by
    rw [Ne, Ideal.span_singleton_eq_top]
    intro hu
    obtain ⟨b, hb⟩ := hu.exists_right_inv
    have hbC : (p : ℂ) * (b : ℂ) = 1 := by
      have := congrArg (Subring.subtype AlgIntRing) hb
      simpa using this
    have hinv : (b : ℂ) = (p : ℂ)⁻¹ := (eq_inv_of_mul_eq_one_right hbC)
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
    have := hp.one_lt
    omega
  obtain ⟨M, hM, hle⟩ := Ideal.exists_le_maximal _ hne
  exact ⟨M, hM, hle (Ideal.mem_span_singleton_self _)⟩

/-- The trivial character of the trivial group is irreducible. -/
@[category test, AMS 20]
theorem isIrrCharacter_trivialCharacter : IsIrrCharacter Unit trivialCharacter := by
  let ρ : Representation ℂ Unit (Fin 1 → ℂ) := 1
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
    simp [ρ, Representation.character, trivialCharacter]

/-- For every prime $p$, the singleton of the trivial character is a $p$-block of the trivial
group. -/
@[category test, AMS 20]
theorem isPBlock_trivialBlock (p : ℕ) (hp : p.Prime) (P : Ideal AlgIntRing) (hP : P.IsMaximal)
    (hpP : (p : AlgIntRing) ∈ P) : IsPBlock p P trivialBlock := by
  refine ⟨hp, hP, hpP, ⟨trivialCharacter, Finset.mem_singleton_self _⟩, ?_, ?_, ?_⟩
  · intro χ hχ
    simp [trivialBlock] at hχ
    rw [show χ = trivialCharacter from hχ]
    exact isIrrCharacter_trivialCharacter
  · intro g
    rw [show blockIdempotentCoeff trivialBlock g = 1 by
      simp [blockIdempotentCoeff, trivialBlock, trivialCharacter]]
    exact ⟨1, 1, fun h => hP.ne_top (Ideal.eq_top_of_isUnit_mem _ h isUnit_one), by simp⟩
  · intro B' hB' hne
    exfalso
    have := Finset.ssubset_singleton_iff.mp hB'
    rw [this] at hne
    simp at hne

/-- The trivial subgroup is a defect group of the unique $p$-block of the trivial group. -/
@[category test, AMS 20]
theorem isDefectGroup_trivialBlock (p : ℕ) (P : Ideal AlgIntRing) :
    IsDefectGroup p P trivialBlock (⊥ : Subgroup Unit) := by
  refine ⟨IsPGroup.of_bot, (), ?_, ?_, bot_le, ?_⟩
  · rw [show blockIdempotentCoeff trivialBlock () = 1 by
      simp [blockIdempotentCoeff, trivialBlock, trivialCharacter]]
    rintro ⟨a, b, ha, hb, hmul⟩
    have hb1 : (b : ℂ) = (a : ℂ) := by simpa using hmul
    have : b = a := Subtype.ext hb1
    subst this
    exact hb ha
  · refine ⟨trivialCharacter, Finset.mem_singleton_self _, ?_⟩
    simp only [centralCharVal, trivialCharacter]
    simp
    rintro ⟨a, b, ha, hb, hmul⟩
    have hb1 : (b : ℂ) = (a : ℂ) := by simpa using hmul
    have : b = a := Subtype.ext hb1
    subst this
    exact hb ha
  · intro Q _ _ _
    exact Subsingleton.elim Q ⊥

/-- The trivial character of the trivial group has height zero. -/
@[category test, AMS 20]
theorem isHeightZero_trivialCharacter (p : ℕ) :
    IsHeightZero p (⊥ : Subgroup Unit) trivialCharacter := by
  refine ⟨1, by simp [trivialCharacter], ?_⟩
  simp

/-- Every character in the unique block of the trivial group has height zero. -/
@[category test, AMS 20]
theorem heightZeroCharacters_trivialBlock (p : ℕ) :
    heightZeroCharacters p (⊥ : Subgroup Unit) trivialBlock = trivialBlock := by
  classical
  unfold heightZeroCharacters
  rw [Finset.filter_eq_self]
  intro χ hχ
  have : χ = trivialCharacter := by
    simp [trivialBlock] at hχ
    exact hχ
  rw [this]
  exact isHeightZero_trivialCharacter p

/-- Olsson's conjecture holds for the trivial group: for every prime $p$, the unique $p$-block of
the trivial group has $k_0(B) = 1 \le 1 = |D : D'|$. -/
@[category test, AMS 20]
theorem olsson_conjecture_unit (p : ℕ) (hp : p.Prime) :
    ∃ P : Ideal AlgIntRing, IsPBlock p P trivialBlock ∧
      IsDefectGroup p P trivialBlock (⊥ : Subgroup Unit) ∧
      (heightZeroCharacters p (⊥ : Subgroup Unit) trivialBlock).card ≤
        (_root_.commutator ↥(⊥ : Subgroup Unit)).index := by
  obtain ⟨P, hP, hpP⟩ := exists_maximal_containing_prime p hp
  refine ⟨P, isPBlock_trivialBlock p hp P hP hpP, isDefectGroup_trivialBlock p P, ?_⟩
  rw [heightZeroCharacters_trivialBlock]
  simp [trivialBlock]

end OlssonConjecture
