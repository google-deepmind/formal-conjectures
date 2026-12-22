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

In 2002, I. M. Isaacs and G. Navarro [IN02, Conjecture B] proposed a congruence refinement of the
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
  groups*, Ann. of Math. (2) **156** (2002), 333–344.
- [Fo03] P. Fong, *The Isaacs–Navarro conjecture for symmetric groups*, J. Algebra **260** (2003),
  154–161.
- [Na09] R. Nath, *The Navarro conjecture for the alternating groups, $p = 2$*, J. Algebra Appl.
  **8** (2009), 837–844.
- [CS26] M. Cabanes and B. Späth, *The McKay conjecture on character degrees*, Ann. of Math. (2)
  **203** (2026), no. 3.
-/

@[expose] public section

namespace IsaacsNavarroConjecture

/-- The set of complex irreducible characters of a group `G` whose degree is congruent
to `a` or `-a` modulo `p`. -/
def irrCharsModP (G : Type*) [Group G] (p : ℕ) (a : ZMod p) : Set (G → ℂ) :=
  {χ : G → ℂ | ∃ (d : ℕ) (ρ : Representation ℂ G (Fin d → ℂ)),
    Representation.IsIrreducible ρ ∧ χ = ρ.character ∧
    ((d : ZMod p) = a ∨ (d : ZMod p) = -a)}

/-- The number $f(G, p, a)$ of complex irreducible characters of `G` with degree congruent to
`a` or `-a` modulo `p`. -/
noncomputable def numIrrCharsModP (G : Type*) [Group G] (p : ℕ) (a : ZMod p) : ℕ :=
  (irrCharsModP G p a).ncard

/-- **The Isaacs–Navarro Conjecture** (Isaacs–Navarro 2002, Conjecture B):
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

/-- Pulling back an irreducible representation along a group isomorphism preserves
irreducibility. -/
@[category API, AMS 20]
theorem isIrreducible_comp_mulEquiv {G H : Type*} [Group G] [Group H]
    {d : ℕ} (e : G ≃* H) (ρ : Representation ℂ G (Fin d → ℂ))
    (hρ : Representation.IsIrreducible ρ) :
    Representation.IsIrreducible (ρ.comp e.symm.toMonoidHom) := by
  have : IsSimpleOrder (Subrepresentation ρ) := hρ
  have hnt : (⊥ : Subrepresentation (ρ.comp e.symm.toMonoidHom)) ≠ ⊤ := by
    intro h
    apply (bot_ne_top : (⊥ : Subrepresentation ρ) ≠ ⊤)
    ext v
    exact iff_of_eq (congrArg (fun S : Subrepresentation (ρ.comp e.symm.toMonoidHom) => v ∈ S.toSubmodule) h)
  have : Nontrivial (Subrepresentation (ρ.comp e.symm.toMonoidHom)) := ⟨⟨⊥, ⊤, hnt⟩⟩
  refine ⟨fun W => ?_⟩
  let W' : Subrepresentation ρ :=
    { toSubmodule := W.toSubmodule
      apply_mem_toSubmodule := fun g v hv => by
        have h := W.apply_mem_toSubmodule (e g) hv
        simpa [MonoidHom.comp_apply] using h }
  rcases eq_bot_or_eq_top W' with hbot | htop
  · left
    ext v
    exact iff_of_eq (congrArg (fun S : Subrepresentation ρ => v ∈ S.toSubmodule) hbot)
  · right
    ext v
    exact iff_of_eq (congrArg (fun S : Subrepresentation ρ => v ∈ S.toSubmodule) htop)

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
    · rintro ⟨χ, ⟨d, ρ, hρ, rfl, hmod⟩, rfl⟩
      refine ⟨d, ρ.comp e.symm.toMonoidHom, isIrreducible_comp_mulEquiv e ρ hρ, ?_, hmod⟩
      ext h
      simp [φ, Representation.character]
    · rintro ⟨d, ρ, hρ, rfl, hmod⟩
      refine ⟨ρ.character ∘ e, ⟨d, ρ.comp e.toMonoidHom,
        isIrreducible_comp_mulEquiv e.symm ρ hρ, ?_, hmod⟩, ?_⟩
      · ext g
        simp [Representation.character]
      · ext h
        simp [φ]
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
  refine ⟨1, Representation.trivial ℂ G (Fin 1 → ℂ), ?_, ?_, Or.inl (by simp)⟩
  · have hnt : (⊥ : Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ))) ≠ ⊤ := by
      intro h
      have h1 : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin 1 → ℂ)) := by
        have := iff_of_eq (congrArg (fun S : Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ)) =>
          (fun _ : Fin 1 => (1 : ℂ)) ∈ S.toSubmodule) h)
        exact this.mpr trivial
      have h0 := congrFun ((Submodule.mem_bot ℂ).mp h1) 0
      exact one_ne_zero h0
    have : Nontrivial (Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ))) := ⟨⟨⊥, ⊤, hnt⟩⟩
    refine ⟨fun W => ?_⟩
    by_cases h : W.toSubmodule = ⊥
    · left
      ext v
      exact iff_of_eq (congrArg (fun S : Submodule ℂ (Fin 1 → ℂ) => v ∈ S) h)
    · right
      obtain ⟨v, hvW, hv0⟩ : ∃ v ∈ W.toSubmodule, v ≠ 0 := by
        by_contra h'
        push Not at h'
        apply h
        ext x
        simp only [Submodule.mem_bot]
        exact ⟨h' x, fun hx => hx ▸ W.toSubmodule.zero_mem⟩
      have hv0' : v 0 ≠ 0 := by
        intro hz
        apply hv0
        ext i
        rw [Fin.eq_zero i]
        exact hz
      ext w
      change w ∈ W.toSubmodule ↔ w ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ))
      simp only [Submodule.mem_top, iff_true]
      have hw : w = (w 0 / v 0) • v := by
        ext i
        rw [Fin.eq_zero i]
        simp [div_mul_cancel₀ _ hv0']
      rw [hw]
      exact W.toSubmodule.smul_mem (w 0 / v 0) hvW
  · ext g
    simp [Representation.character, Representation.trivial]

end IsaacsNavarroConjecture
