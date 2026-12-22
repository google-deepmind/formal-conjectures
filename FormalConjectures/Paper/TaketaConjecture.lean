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
# Taketa's Problem (Derived Length and Character Degrees)

For a finite group $G$, let $\operatorname{cd}(G)$ denote the set of degrees of the complex
irreducible characters of $G$, and for a solvable group $G$, let $\operatorname{dl}(G)$ denote its
derived length (the smallest $n \in \mathbb{N}$ such that the $n$-th derived subgroup
$G^{(n)}$ is trivial).

In 1930, Kiyosi Taketa [Ta30] proved that every finite monomial group ($M$-group) is solvable and
satisfies $\operatorname{dl}(G) \le |\operatorname{cd}(G)|$. **Taketa's problem** (also known as
**Taketa's conjecture** or the **Isaacs–Seitz conjecture** [Hu67, Is76]) asks whether this
inequality holds for *every* finite solvable group $G$:
$$\operatorname{dl}(G) \le |\operatorname{cd}(G)|.$$

The inequality is known to hold for all $M$-groups [Ta30], all finite solvable groups with
$|\operatorname{cd}(G)| \le 4$ [Is75], and all finite solvable groups with
$|\operatorname{cd}(G)| = 5$ [Le01]. Gluck [Gl85] established the general linear upper bound
$\operatorname{dl}(G) \le 2 |\operatorname{cd}(G)|$, and Keller [Ke02] obtained a logarithmic
asymptotic bound, but Taketa's original bound $\operatorname{dl}(G) \le |\operatorname{cd}(G)|$
remains open in general.

*References:*
- [Ta30] K. Taketa, *Über die Gruppen, deren Darstellungen sich sämtlich auf monomiale Gestalt
  transformieren lassen*, Proc. Imp. Acad. **6** (1930), 31–33.
- [Hu67] B. Huppert, *Endliche Gruppen I*, Springer, 1967, Chapter V, §18.
- [Is75] I. M. Isaacs, *Character degrees and derived length of a solvable group*, Canad. J. Math.
  **27** (1975), 146–151.
- [Is76] I. M. Isaacs, *Character Theory of Finite Groups*, Academic Press, 1976, Chapter 12.
- [Gl85] D. Gluck, *Bounding the number of character degrees of a solvable group*, J. London Math.
  Soc. (2) **31** (1985), 457–462.
- [Le01] M. L. Lewis, *Derived lengths of solvable groups having five irreducible character degrees
  I*, Algebr. Represent. Theory **4** (2001), 469–489.
- [Ke02] T. M. Keller, *Orbit sizes and character degrees, III*, J. Reine Angew. Math. **545**
  (2002), 1–17.
-/

@[expose] public section

namespace TaketaConjecture

/-- The derived length $\operatorname{dl}(G)$ of a group $G$, defined as the least $n \in \mathbb{N}$
such that the $n$-th term of the derived series of $G$ is trivial. -/
noncomputable def derivedLength (G : Type*) [Group G] : ℕ :=
  sInf {n : ℕ | Subgroup.derivedSeries G n = ⊥}

/-- Predicate that $d \in \mathbb{N}$ is the degree of an irreducible complex representation of
$G$. -/
def IsIrrCharDegree (G : Type*) [Group G] (d : ℕ) : Prop :=
  ∃ ρ : Representation ℂ G (Fin d → ℂ), Representation.IsIrreducible ρ

/-- The set $\operatorname{cd}(G)$ of degrees of complex irreducible characters of $G$. -/
def charDegrees (G : Type*) [Group G] : Set ℕ :=
  {d : ℕ | IsIrrCharDegree G d}

/--
**Taketa's Problem (Conjecture)** [Ta30, Is76]:
For every finite solvable group $G$, the derived length of $G$ is at most the number of distinct
complex irreducible character degrees of $G$:
$$\operatorname{dl}(G) \le |\operatorname{cd}(G)|.$$
-/
@[category research open, AMS 20]
theorem taketa_conjecture (G : Type*) [Group G] [Fintype G] [Group.IsSolvable G] :
    derivedLength G ≤ (charDegrees G).ncard := by
  sorry

/-- Every irreducible complex character degree of a group $G$ is positive. -/
@[category API, AMS 20]
theorem irred_degree_pos {G : Type*} [Group G] {d : ℕ} (hd : IsIrrCharDegree G d) :
    0 < d := by
  rcases hd with ⟨ρ, hρ⟩
  by_contra h0
  have hd0 : d = 0 := by omega
  subst hd0
  have hbot_top : (⊥ : Subrepresentation ρ) = ⊤ := by
    ext x
    exact ⟨fun _ => trivial, fun _ => by rw [Subsingleton.elim x 0]; exact Submodule.zero_mem _⟩
  exact hρ.bot_ne_top hbot_top

/-- Every group $G$ has an irreducible complex representation of degree $1$ (the trivial
representation), so $1 \in \operatorname{cd}(G)$. -/
@[category API, AMS 20]
theorem one_mem_charDegrees (G : Type*) [Group G] : 1 ∈ charDegrees G := by
  refine ⟨Representation.trivial ℂ G (Fin 1 → ℂ), ?_⟩
  have hnt : Nontrivial (Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ))) := by
    refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
    have hmem : (fun _ : Fin 1 => (1 : ℂ)) ∈
        (⊤ : Subrepresentation (Representation.trivial ℂ G (Fin 1 → ℂ))) := trivial
    rw [← h] at hmem
    have h0 : (fun _ : Fin 1 => (1 : ℂ)) = 0 := hmem
    exact one_ne_zero (congr_fun h0 0)
  refine @IsSimpleOrder.mk _ _ _ hnt (fun W => ?_)
  have hfin : Module.finrank ℂ (Fin 1 → ℂ) = 1 := by simp
  have hle : Module.finrank ℂ W.toSubmodule ≤ 1 :=
    (Submodule.finrank_le W.toSubmodule).trans_eq hfin
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · left
    ext x
    have hbot : W.toSubmodule = ⊥ := Submodule.finrank_eq_zero.mp h0
    change x ∈ W.toSubmodule ↔ x ∈ (⊥ : Submodule ℂ (Fin 1 → ℂ))
    rw [hbot]
  · right
    ext x
    have htop : W.toSubmodule = ⊤ := Submodule.eq_top_of_finrank_eq (h1.trans hfin.symm)
    change x ∈ W.toSubmodule ↔ x ∈ (⊤ : Submodule ℂ (Fin 1 → ℂ))
    rw [htop]

/-- Every irreducible complex character degree of a finite group $G$ is at most $|G|$. -/
@[category API, AMS 20]
theorem irred_degree_le_card {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (hd : IsIrrCharDegree G d) : d ≤ Fintype.card G := by
  rcases hd with ⟨ρ, hρ⟩
  have hpos : 0 < d := irred_degree_pos ⟨ρ, hρ⟩
  let v : Fin d → ℂ := Pi.single ⟨0, hpos⟩ 1
  have hv : v ≠ 0 := by
    intro h
    have := congr_fun h ⟨0, hpos⟩
    simp [v] at this
  let S : Set (Fin d → ℂ) := Set.range (fun g : G => ρ g v)
  let W : Subrepresentation ρ :=
    { toSubmodule := Submodule.span ℂ S
      apply_mem_toSubmodule := by
        intro g x hx
        refine Submodule.span_induction ?_ ?_ ?_ ?_ hx
        · rintro _ ⟨h, rfl⟩
          apply Submodule.subset_span
          refine ⟨g * h, ?_⟩
          simp [map_mul]
        · simp
        · intro a b _ _ ha hb
          simpa [map_add] using Submodule.add_mem _ ha hb
        · intro c a _ ha
          simpa [map_smul] using Submodule.smul_mem _ c ha }
  have hW_ne : W ≠ ⊥ := by
    intro hbot
    have hvW : v ∈ W := by
      apply Submodule.subset_span
      exact ⟨1, by simp⟩
    rw [hbot] at hvW
    exact hv hvW
  have hW_top : W = ⊤ := (hρ.eq_bot_or_eq_top W).resolve_left hW_ne
  have hspan : Submodule.span ℂ S = ⊤ := congr_arg Subrepresentation.toSubmodule hW_top
  have hrank : Module.finrank ℂ (Fin d → ℂ) ≤ Fintype.card G := by
    calc Module.finrank ℂ (Fin d → ℂ)
        = Module.finrank ℂ (⊤ : Submodule ℂ (Fin d → ℂ)) := (finrank_top ℂ (Fin d → ℂ)).symm
      _ = Module.finrank ℂ (Submodule.span ℂ S) := by rw [hspan]
      _ ≤ Fintype.card G := by
          have hS : S = ↑(Finset.univ.image (fun g : G => ρ g v)) := by
            ext x
            simp [S]
          rw [hS]
          calc Module.finrank ℂ (Submodule.span ℂ (↑(Finset.univ.image (fun g : G => ρ g v)) : Set (Fin d → ℂ)))
              ≤ (Finset.univ.image (fun g : G => ρ g v)).card := by
                simpa using finrank_span_le_card (R := ℂ) (↑(Finset.univ.image (fun g : G => ρ g v)) : Set (Fin d → ℂ))
            _ ≤ Finset.univ.card := Finset.card_image_le
            _ = Fintype.card G := Finset.card_univ
  simpa using hrank

/-- The set of complex irreducible character degrees of a finite group is finite. -/
@[category API, AMS 20]
theorem charDegrees_finite (G : Type*) [Group G] [Fintype G] : (charDegrees G).Finite := by
  refine (Set.finite_Iic (Fintype.card G)).subset ?_
  intro d hd
  exact irred_degree_le_card hd

/-- Sanity check: the trivial group has derived length $0$. -/
@[category test, AMS 20]
theorem derivedLength_eq_zero_of_subsingleton (G : Type*) [Group G] [Subsingleton G] :
    derivedLength G = 0 := by
  have h0 : (0 : ℕ) ∈ {n : ℕ | Subgroup.derivedSeries G n = ⊥} := by
    simp only [Set.mem_ofPred_eq, Subgroup.derivedSeries_zero]
    ext x
    simp [Subsingleton.elim x 1]
  exact Nat.eq_zero_of_le_zero (Nat.sInf_le h0)

/-- Sanity check: Taketa's conjecture holds for every finite abelian group
($\operatorname{dl}(G) \le 1 \le |\operatorname{cd}(G)|$). -/
@[category test, AMS 20]
theorem taketa_conjecture_commGroup (G : Type*) [CommGroup G] [Fintype G] :
    derivedLength G ≤ (charDegrees G).ncard := by
  have hdl : derivedLength G ≤ 1 := by
    apply Nat.sInf_le
    simp only [Set.mem_ofPred_eq, Subgroup.derivedSeries_one, commutator]
    rw [Subgroup.commutator_eq_bot_iff_le_centralizer]
    intro x _ y _
    exact mul_comm y x
  have hcd : 1 ≤ (charDegrees G).ncard := by
    have hpos : 0 < (charDegrees G).ncard :=
      (Set.ncard_pos (charDegrees_finite G)).mpr ⟨1, one_mem_charDegrees G⟩
    omega
  omega

end TaketaConjecture
