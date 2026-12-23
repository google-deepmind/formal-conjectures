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
# The Alperin--McKay conjecture for odd primes

Let $G$ be a finite group, $p$ a prime, and $B$ a $p$-block of $G$ with defect group $D$. Write
$b$ for the Brauer correspondent of $B$ in $N_G(D)$. The Alperin--McKay conjecture asserts that
$B$ and $b$ have the same number of height-zero irreducible characters:
$$|\operatorname{Irr}_0(B)| = |\operatorname{Irr}_0(b)|.$$
A character $\chi$ of a block with defect group $D$ has height zero when
$v_p(\chi(1)) = v_p(|G|) - v_p(|D|)$.

Blocks are defined by Osima's criterion, and defect groups by Brauer's defect-class
characterization. The Brauer correspondent is the block of $N_G(D)$ whose block idempotent is the
image of the block idempotent of $B$ under the Brauer homomorphism. Brauer's first main theorem
says that this correspondent exists and is unique.

Ruhstorfer proved the conjecture for $p = 2$. Cabanes and Späth proved the ordinary McKay
conjecture. The Alperin--McKay conjecture remains open for odd primes.

*References:*
- [Alp76] J. L. Alperin, *The main problem of block theory*, Proceedings of the Conference on
  Finite Groups, Academic Press, 1976, 341–356.
- [Ruh25] L. Ruhstorfer, *The Alperin--McKay and Brauer's height zero conjecture for the prime 2*,
  Ann. of Math. **201** (2025), 379–457.
- [CS26] M. Cabanes and B. Späth, *The McKay conjecture on character degrees*, Ann. of Math.
  **203** (2026), 933–1032.
- [Isa76] I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Chapter 15.
- [Nav98] G. Navarro, *Characters and Blocks of Finite Groups*, Cambridge University Press, 1998.

*AMS classification:* 20C20, 20C15.
-/

@[expose] public section

namespace AlperinMcKayConjecture

/-- Subring of algebraic integers inside $\mathbb{C}$. -/
def AlgIntRing : Subring ℂ := (integralClosure ℤ ℂ).toSubring

/-- Membership in the localization of the algebraic integers at an ideal. -/
def InLocalRing (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Membership in the maximal ideal of that localization. -/
def InLocalMaxIdeal (P : Ideal AlgIntRing) (z : ℂ) : Prop :=
  ∃ a b : AlgIntRing, a ∈ P ∧ b ∉ P ∧ z * (b : ℂ) = (a : ℂ)

/-- Two local integers are congruent modulo the maximal ideal. -/
def CongruentMod (P : Ideal AlgIntRing) (z w : ℂ) : Prop :=
  InLocalRing P z ∧ InLocalRing P w ∧ InLocalMaxIdeal P (z - w)

/-- Irreducible complex characters, as characters of irreducible representations. -/
def IsIrrCharacter (G : Type) [Group G] [Fintype G] (χ : G → ℂ) : Prop :=
  ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character

/-- Coefficient at $g$ of the central idempotent of a set of irreducible characters. -/
noncomputable def blockIdempotentCoeff {G : Type} [Group G] [Fintype G]
    (B : Finset (G → ℂ)) (g : G) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ χ ∈ B, χ 1 * χ g⁻¹

open Classical in
/-- Central character value $\omega_\chi(\hat x)$. -/
noncomputable def centralCharVal {G : Type} [Group G] [Fintype G]
    (χ : G → ℂ) (x : G) : ℂ :=
  ((Finset.univ.filter fun g : G => IsConj x g).card : ℂ) * χ x / χ 1

/-- Osima's criterion for a $p$-block. -/
def IsPBlock {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) : Prop :=
  p.Prime ∧ P.IsMaximal ∧ (p : AlgIntRing) ∈ P ∧ B.Nonempty ∧
    (∀ χ ∈ B, IsIrrCharacter G χ) ∧
    (∀ g : G, InLocalRing P (blockIdempotentCoeff B g)) ∧
    ∀ B' ⊂ B, B'.Nonempty → ∃ g : G, ¬ InLocalRing P (blockIdempotentCoeff B' g)

/-- Brauer's defect-class characterization of a defect group. -/
def IsDefectGroup {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G) : Prop :=
  IsPGroup p D ∧ ∃ x : G,
    ¬ InLocalMaxIdeal P (blockIdempotentCoeff B x) ∧
    (∃ χ ∈ B, ¬ InLocalMaxIdeal P (centralCharVal χ x)) ∧
    D ≤ Subgroup.centralizer {x} ∧
    ∀ Q : Subgroup G, IsPGroup p Q → D ≤ Q → Q ≤ Subgroup.centralizer {x} → Q = D

/-- Height zero: $v_p(\chi(1)) = v_p(|G|) - v_p(|D|)$. -/
def IsHeightZero {G : Type} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (χ : G → ℂ) : Prop :=
  ∃ d : ℕ, χ 1 = d ∧
    multiplicity p d = multiplicity p (Fintype.card G) - multiplicity p (Nat.card D)

open Classical in
/-- The height-zero characters in a block. -/
noncomputable def heightZeroCharacters {G : Type} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (B : Finset (G → ℂ)) : Finset (G → ℂ) :=
  B.filter (IsHeightZero p D)

open Classical in
/-- The Brauer correspondent of a block in the normalizer of a defect group. -/
def IsBrauerCorrespondent {G : Type} [Group G] [Fintype G]
    (p : ℕ) (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G)
    (b : Finset (Subgroup.normalizer (D : Set G) → ℂ)) : Prop :=
  let N := Subgroup.normalizer (D : Set G)
  letI : Fintype N := Fintype.ofFinite N
  IsPBlock p P b ∧
    IsDefectGroup p P b (D.subgroupOf N) ∧
    ∀ n : N,
      CongruentMod P (blockIdempotentCoeff b n)
        (if (n : G) ∈ Subgroup.centralizer (D : Set G) then blockIdempotentCoeff B n else 0)

/-- A normal subgroup has normalizer equal to the whole group. -/
@[category test, AMS 20]
theorem normalizer_eq_top_of_normal {G : Type} [Group G] (D : Subgroup G) [D.Normal] :
    Subgroup.normalizer (D : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top (H := D)

/-- The $p$-adic valuation of $1$ is zero. -/
@[category test, AMS 20]
theorem multiplicity_one {p : ℕ} (hp : p.Prime) : multiplicity p 1 = 0 :=
  multiplicity_eq_zero_of_not_dvd hp.not_dvd_one

/-- Height zero for the trivial degree, relative to a Sylow subgroup, means that the degree is
not divisible by $p$ to a positive power beyond the $p'$-part of the index. For degree $1$ and a
Sylow subgroup, the height-zero valuation is zero. -/
@[category test, AMS 20]
theorem heightZero_degree_one_of_sylow {G : Type} [Group G] [Fintype G]
    {p : ℕ} (hp : p.Prime) (P : Sylow p G) {χ : G → ℂ} (hχ : χ 1 = (1 : ℂ))
    (hval : multiplicity p (Fintype.card G) = multiplicity p (Nat.card (P : Subgroup G))) :
    IsHeightZero p (P : Subgroup G) χ := by
  refine ⟨1, ?_, ?_⟩
  · simpa using hχ
  · rw [hval, Nat.sub_self, multiplicity_one hp]

open Classical in
/-- Height-zero characters of a block form a subset of the block. -/
@[category test, AMS 20]
theorem heightZeroCharacters_subset {G : Type} [Group G] [Fintype G]
    (p : ℕ) (D : Subgroup G) (B : Finset (G → ℂ)) :
    heightZeroCharacters p D B ⊆ B :=
  Finset.filter_subset _ _

/-- If a defect group is normal, the comparison group in the Alperin--McKay conjecture is $G$
itself. -/
@[category test, AMS 20]
theorem normal_defect_normalizer_eq_top {G : Type} [Group G] [Fintype G]
    {p : ℕ} {P : Ideal AlgIntRing} {B : Finset (G → ℂ)} {D : Subgroup G}
    (_hB : IsPBlock p P B) (_hD : IsDefectGroup p P B D) [D.Normal] :
    Subgroup.normalizer (D : Set G) = ⊤ :=
  Subgroup.normalizer_eq_top (H := D)

/--
The Alperin--McKay conjecture for odd primes. For every finite group $G$, every odd prime $p$,
every $p$-block $B$ with defect group $D$, and every Brauer correspondent $b$ of $B$ in
$N_G(D)$, the blocks $B$ and $b$ have equally many height-zero irreducible characters.
-/
@[category research open, AMS 20]
theorem alperin_mckay_conjecture_odd_prime :
    ∀ (G : Type) [Group G] [Fintype G] (p : ℕ), p.Prime → p ≠ 2 →
      ∀ (P : Ideal AlgIntRing) (B : Finset (G → ℂ)) (D : Subgroup G),
        IsPBlock p P B → IsDefectGroup p P B D →
          ∀ b : Finset (Subgroup.normalizer (D : Set G) → ℂ),
            IsBrauerCorrespondent p P B D b →
              letI : Fintype (Subgroup.normalizer (D : Set G)) :=
                Fintype.ofFinite _
              (heightZeroCharacters p D B).card =
                (heightZeroCharacters p (D.subgroupOf (Subgroup.normalizer (D : Set G))) b).card := by
  sorry

end AlperinMcKayConjecture
