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
# The Isaacs–Navarro Conjecture

In 2002, I. M. Isaacs and G. Navarro [IN02, Conjecture A] proposed a congruence refinement of the
McKay conjecture. Given a finite group $G$, a prime $p$, and an integer $a$ not divisible by $p$,
let $f(G, p, a)$ denote the number of complex irreducible characters of $G$ whose degree is
congruent to $a$ or $-a$ modulo $p$. The **Isaacs–Navarro Conjecture** asserts that for any Sylow
$p$-subgroup $P$ of $G$,
$$f(G, p, a) = f(N_G(P), p, a).$$

Summing over all pairs $\{a, -a\} \subseteq (\mathbb{Z}/p\mathbb{Z})^\times$ recovers the McKay
conjecture (proved by Cabanes and Späth [CS26]). The Isaacs–Navarro conjecture has been verified
for symmetric groups [Fo03], alternating groups [Na09], and finite $p$-solvable groups, while the
general case for arbitrary finite groups remains open.

*References:*
- [IN02] I. M. Isaacs and G. Navarro, *New refinements of the McKay conjecture for arbitrary finite
  groups*, Ann. of Math. (2) **156** (2002), 333–344, Conjecture A (p. 334),
  [arXiv:math/0411171](https://arxiv.org/pdf/math/0411171#page=2).
- [Fo03] P. Fong, *The Isaacs–Navarro conjecture for symmetric groups*, J. Algebra **260** (2003),
  154–161.
- [Na09] R. Nath, *The Isaacs–Navarro conjecture for the alternating groups*, J. Algebra **321**
  (2009), 2630–2648,
  [ScienceDirect](https://www.sciencedirect.com/science/article/pii/S0021869309000040).
- [CS26] M. Cabanes and B. Späth, *The McKay conjecture on character degrees*, Ann. of Math. (2)
  **203** (2026), no. 3.
-/

@[expose] public section

open Representation

namespace IsaacsNavarroConjecture

/-- The set of complex irreducible characters of a group `G` whose degree is congruent
to `a` or `-a` modulo `p`. -/
def irrCharsModP (G : Type*) [Group G] (p : ℕ) (a : ZMod p) : Set (G → ℂ) :=
  {χ : G → ℂ | IsIrrCharacter G χ ∧
    ((charDeg χ : ZMod p) = a ∨ (charDeg χ : ZMod p) = -a)}

/-- The number $f(G, p, a)$ of complex irreducible characters of `G` with degree congruent to
`a` or `-a` modulo `p`. -/
noncomputable def numIrrCharsModP (G : Type*) [Group G] (p : ℕ) (a : ZMod p) : ℕ :=
  (irrCharsModP G p a).ncard

/-- **The Isaacs–Navarro Conjecture** (Isaacs–Navarro 2002, Conjecture A):
For every finite group $G$, every prime $p$, every Sylow $p$-subgroup $P$ of $G$, and every
nonzero residue $a \in (\mathbb{Z}/p\mathbb{Z})^\times$, the number of complex irreducible
characters of $G$ whose degree is congruent to $\pm a \pmod p$ equals the corresponding
number for the normalizer $N_G(P)$. -/
@[category research open, AMS 20]
theorem isaacs_navarro_conjecture
    (G : Type*) [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (a : ZMod p) (ha : a ≠ 0) :
    numIrrCharsModP G p a = numIrrCharsModP (Subgroup.normalizer (P : Set G)) p a := by
  sorry

/-- Symmetry in the residue class: $f(G, p, -a) = f(G, p, a)$. -/
@[category API, AMS 20]
theorem numIrrCharsModP_neg (G : Type*) [Group G] (p : ℕ) (a : ZMod p) :
    numIrrCharsModP G p (-a) = numIrrCharsModP G p a := by
  unfold numIrrCharsModP irrCharsModP
  congr 1
  ext χ
  simp only [Set.mem_ofPred_eq, neg_neg, or_comm]

/-- Isomorphic groups have the same count $f(G, p, a)$. -/
@[category API, AMS 20]
theorem numIrrCharsModP_congr {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (p : ℕ) (a : ZMod p) :
    numIrrCharsModP G p a = numIrrCharsModP H p a := by
  unfold numIrrCharsModP
  let φ : (G → ℂ) ≃ (H → ℂ) := Equiv.arrowCongr e (Equiv.refl ℂ)
  have himg : φ '' irrCharsModP G p a = irrCharsModP H p a := by
    ext ψ
    constructor
    · rintro ⟨χ, ⟨⟨d, ρ, hρ, rfl⟩, hmod⟩, rfl⟩
      let ρ' : Representation ℂ H (Fin d → ℂ) := ρ.comp e.symm.toMonoidHom
      have hch : φ ρ.character = ρ'.character := by
        ext h; simp [φ, ρ', Representation.character]
      rw [hch]
      refine ⟨⟨d, ρ', isIrreducible_comp_mulEquiv e ρ hρ, rfl⟩, ?_⟩
      simpa [charDeg_character] using hmod
    · rintro ⟨⟨d, ρ, hρ, rfl⟩, hmod⟩
      refine ⟨ρ.character ∘ e, ⟨⟨d, ρ.comp e.toMonoidHom,
        isIrreducible_comp_mulEquiv e.symm ρ hρ, ?_⟩, ?_⟩, ?_⟩
      · ext g; simp [Representation.character]
      · have hdeg : charDeg (ρ.character ∘ e) = d := by
          unfold charDeg; simp [Representation.character]
        simpa [hdeg, charDeg_character] using hmod
      · ext h; simp [φ]
  rw [← himg, Set.ncard_image_of_injective _ φ.injective]

/-- The Isaacs–Navarro Conjecture holds whenever the Sylow $p$-subgroup $P$ is normal in $G$. -/
@[category test, AMS 20]
theorem isaacs_navarro_of_normal_sylow
    (G : Type*) [Group G] [Finite G]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G)
    (hP : (P : Subgroup G).Normal) (a : ZMod p) :
    numIrrCharsModP G p a = numIrrCharsModP (Subgroup.normalizer (P : Set G)) p a := by
  have hnorm : Subgroup.normalizer (P : Set G) = ⊤ := Subgroup.normalizer_eq_top_iff.mpr hP
  exact numIrrCharsModP_congr (Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr hnorm.symm)) p a

/-- The Isaacs–Navarro Conjecture holds for every finite abelian group. -/
@[category test, AMS 20]
theorem isaacs_navarro_commGroup
    (G : Type*) [CommGroup G] [Finite G]
    (p : ℕ) [Fact p.Prime] (P : Sylow p G) (a : ZMod p) :
    numIrrCharsModP G p a = numIrrCharsModP (Subgroup.normalizer (P : Set G)) p a :=
  isaacs_navarro_of_normal_sylow G p P inferInstance a

/-- The trivial character always belongs to `irrCharsModP G p 1`. -/
@[category test, AMS 20]
theorem trivial_mem_irrCharsModP_one (G : Type*) [Group G] (p : ℕ) :
    (fun _ : G => (1 : ℂ)) ∈ irrCharsModP G p 1 := by
  refine ⟨isIrrCharacter_trivial G, Or.inl ?_⟩
  simp [charDeg]

end IsaacsNavarroConjecture
