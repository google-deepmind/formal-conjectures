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
# Huppert's $\rho$–$\sigma$ Conjecture

For a finite group $G$, let $\operatorname{cd}(G)$ denote the set of degrees of irreducible complex
representations (equivalently, irreducible complex characters) of $G$. Let $\rho(G)$ be the set
of primes dividing at least one degree in $\operatorname{cd}(G)$, and let $\sigma(G)$ be the
maximum number of distinct prime divisors of a single degree in $\operatorname{cd}(G)$.

In the 1980s, Bertram Huppert conjectured that:
- For every finite solvable group $G$, $|\rho(G)| \le 2\sigma(G)$.
- For every finite group $G$, $|\rho(G)| \le 3\sigma(G)$.

Both inequalities are best possible in general, and both remain open. For solvable groups,
Gluck (1985) established the first linear bound, Manz and Wolf (1993) proved
$|\rho(G)| \le 3\sigma(G) + 2$, and Akhlaghi, Dolfi, and Pacifici (2021, Corollary 4.6) improved
this to $|\rho(G)| \le 3\sigma(G)$, while the stronger solvable conjecture with factor $2$ remains
open. For general finite groups, the best known linear bounds remain larger than $3\sigma(G)$.

*References:*
- B. Huppert, *Research in representation theory at Mainz (1984–1990)*, Progr. Math. **95**
  (1991), 17–36.
- O. Manz and T. R. Wolf, *Representations of Solvable Groups*, London Math. Soc. Lecture Note
  Ser. **185**, Cambridge University Press, 1993.
- Z. Akhlaghi, S. Dolfi, and E. Pacifici, *On Huppert's $\rho$–$\sigma$ conjecture*,
  [arXiv:2103.14316](https://arxiv.org/abs/2103.14316) (2021).
-/

@[expose] public section

namespace HuppertRhoSigmaConjecture

/-- The set $\rho(G)$ of primes dividing some irreducible complex character degree of $G$. -/
def rhoSet (G : Type) [Group G] : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ d ∈ Group.characterDegrees G, p ∣ d}

/-- The cardinality $|\rho(G)|$ of the set of primes dividing some irreducible complex character
degree of $G$. -/
noncomputable def rho (G : Type) [Group G] : ℕ :=
  (rhoSet G).ncard

/-- The maximum number $\sigma(G)$ of distinct prime divisors of a single irreducible complex
character degree of $G$. -/
noncomputable def sigma (G : Type) [Group G] : ℕ :=
  sSup {k : ℕ | ∃ d ∈ Group.characterDegrees G, d.primeFactors.card = k}

/-- **Huppert's $\rho$–$\sigma$ Conjecture (solvable groups).**
For every finite solvable group $G$, $|\rho(G)| \le 2\sigma(G)$. -/
@[category research open, AMS 20]
theorem huppert_rho_sigma_conjecture_solvable :
    ∀ (G : Type) [Group G] [Fintype G], Group.IsSolvable G → rho G ≤ 2 * sigma G := by
  sorry

/-- **Huppert's $\rho$–$\sigma$ Conjecture (general finite groups).**
For every finite group $G$, $|\rho(G)| \le 3\sigma(G)$. -/
@[category research open, AMS 20]
theorem huppert_rho_sigma_conjecture :
    ∀ (G : Type) [Group G] [Fintype G], rho G ≤ 3 * sigma G := by
  sorry

open CategoryTheory in
/-- For any finite abelian group $G$, every irreducible complex representation has degree $1$,
so $\operatorname{cd}(G) = \{1\}$. -/
@[category test, AMS 20]
theorem charDegrees_commGroup (G : Type) [CommGroup G] [Fintype G] :
    Group.characterDegrees G = {1} := by
  ext d
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨V, hV, rfl⟩
    have : Representation.IsIrreducible V.ρ := by
      have hnt : Nontrivial (Subrepresentation V.ρ) := by
        refine ⟨⟨⊥, ⊤, fun h => ?_⟩⟩
        have hsub : Subsingleton V := by
          refine ⟨fun x y => ?_⟩
          have hx : x ∈ (⊤ : Subrepresentation V.ρ) := trivial
          have hy : y ∈ (⊤ : Subrepresentation V.ρ) := trivial
          rw [← h] at hx hy
          have hx0 : x = 0 := hx
          have hy0 : y = 0 := hy
          rw [hx0, hy0]
        have hid : (𝟙 V : V ⟶ V) = 0 := by ext x; exact Subsingleton.elim _ _
        exact (hV.mono_isIso_iff_nonzero (𝟙 V)).mp inferInstance hid
      refine @IsSimpleOrder.mk _ _ _ hnt (fun W => ?_)
      let ρW : Representation ℂ G W.toSubmodule :=
        { toFun := fun g => (V.ρ g).restrict (W.apply_mem_toSubmodule g)
          map_one' := by ext ⟨x, hx⟩; simp
          map_mul' := fun g₁ g₂ => by ext ⟨x, hx⟩; simp }
      let VW : FDRep ℂ G := FDRep.of ρW
      let inc : VW ⟶ V :=
        { hom := FGModuleCat.ofHom W.toSubmodule.subtype
          comm := fun g => by ext ⟨x, hx⟩; rfl }
      have hmono : Mono inc := by
        refine ⟨fun {Z} a b hab => ?_⟩
        ext z
        have h := congr_arg (fun m : Z ⟶ V => m.hom.hom.hom z) hab
        exact h
      by_cases hinc : inc = 0
      · left
        ext x
        change x ∈ W.toSubmodule ↔ x = 0
        constructor
        · intro hx
          exact congr_arg (fun m : VW ⟶ V => m.hom.hom.hom ⟨x, hx⟩) hinc
        · rintro rfl
          exact W.toSubmodule.zero_mem
      · right
        have hiso : IsIso inc := (hV.mono_isIso_iff_nonzero inc).mpr hinc
        ext x
        constructor
        · intro _; trivial
        · intro _
          have hcomp := IsIso.inv_hom_id inc
          have hx : (((inv inc).hom.hom.hom x : W.toSubmodule) : V) = x :=
            congr_arg (fun m : V ⟶ V => m.hom.hom.hom x) hcomp
          exact hx ▸ ((inv inc).hom.hom.hom x).2
    exact Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := V.ρ)
  · rintro rfl
    exact Group.one_mem_characterDegrees G

/-- For any finite abelian group $G$, $\rho(G) = 0$ and $\sigma(G) = 0$. -/
@[category test, AMS 20]
theorem rho_and_sigma_commGroup (G : Type) [CommGroup G] [Fintype G] :
    rho G = 0 ∧ sigma G = 0 := by
  have hcd := charDegrees_commGroup G
  have hrhoSet : rhoSet G = ∅ := by
    ext p
    simp only [rhoSet, hcd, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hp
    exact hp.not_dvd_one
  have hsigmaSet : {k : ℕ | ∃ d ∈ Group.characterDegrees G, d.primeFactors.card = k} = {0} := by
    ext k
    simp [hcd, eq_comm]
  constructor
  · simp [rho, hrhoSet]
  · simp [sigma, hsigmaSet]

/-- Huppert's $\rho$–$\sigma$ conjecture holds for every finite abelian group $G$. -/
@[category test, AMS 20]
theorem huppert_rho_sigma_commGroup (G : Type) [CommGroup G] [Fintype G] :
    rho G ≤ 2 * sigma G := by
  obtain ⟨hr, hs⟩ := rho_and_sigma_commGroup G
  simp [hr, hs]

end HuppertRhoSigmaConjecture
