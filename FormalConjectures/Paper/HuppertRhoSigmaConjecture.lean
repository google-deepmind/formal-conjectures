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
Gluck (1985) and later authors established linear bounds; Casolo and Dolfi (2009) proved
$|\rho(G)| \le 3\sigma(G) + 2$ for solvable groups, while for general finite groups the best
known linear bounds remain larger than $3\sigma(G)$.

*References:*
- B. Huppert, *Research in representation theory at Mainz (1984–1990)*, Progr. Math. **95**
  (1991), 17–36.
- O. Manz and T. R. Wolf, *Representations of Solvable Groups*, London Math. Soc. Lecture Note
  Ser. **185**, Cambridge University Press, 1993.
- C. Casolo and S. Dolfi, *Products of primes in conjugacy class sizes and irreducible character
  degrees*, Israel J. Math. **174** (2009), 403–418.
- Z. Akhlaghi, S. Dolfi, and E. Pacifici, *On Huppert's $\rho$–$\sigma$ conjecture*,
  [arXiv:2103.14316](https://arxiv.org/abs/2103.14316) (2021).
-/

@[expose] public section

namespace HuppertRhoSigmaConjecture

/-- The set $\operatorname{cd}(G)$ of degrees of irreducible complex representations of a finite
group $G$. -/
def charDegrees (G : Type*) [Group G] [Fintype G] : Set ℕ :=
  {d : ℕ | ∃ ρ : Representation ℂ G (Fin d → ℂ), Representation.IsIrreducible ρ}

/-- The set $\rho(G)$ of primes dividing some irreducible complex character degree of $G$. -/
def rhoSet (G : Type*) [Group G] [Fintype G] : Set ℕ :=
  {p : ℕ | p.Prime ∧ ∃ d ∈ charDegrees G, p ∣ d}

/-- The cardinality $|\rho(G)|$ of the set of primes dividing some irreducible complex character
degree of $G$. -/
noncomputable def rho (G : Type*) [Group G] [Fintype G] : ℕ :=
  (rhoSet G).ncard

/-- The maximum number $\sigma(G)$ of distinct prime divisors of a single irreducible complex
character degree of $G$. -/
noncomputable def sigma (G : Type*) [Group G] [Fintype G] : ℕ :=
  sSup {k : ℕ | ∃ d ∈ charDegrees G, d.primeFactors.card = k}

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

/-- Every finite group admits the trivial $1$-dimensional irreducible complex representation,
so $1 \in \operatorname{cd}(G)$. -/
@[category test, AMS 20]
theorem one_mem_charDegrees (G : Type*) [Group G] [Fintype G] :
    1 ∈ charDegrees G := by
  refine ⟨Representation.trivial ℂ G (Fin 1 → ℂ), ?_⟩
  rw [Representation.irreducible_iff_isSimpleModule_asModule, isSimpleModule_iff]
  set ρ := Representation.trivial ℂ G (Fin 1 → ℂ)
  have hbot_ne_top : (⊥ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) ≠ ⊤ := by
    intro h
    have h1 : ρ.asModuleEquiv.symm (fun _ => (1 : ℂ)) ∈
        (⊥ : Submodule (MonoidAlgebra ℂ G) ρ.asModule) := by
      rw [h]; trivial
    rw [Submodule.mem_bot] at h1
    have h1' : (fun _ : Fin 1 => (1 : ℂ)) = 0 := by
      simpa using congrArg ρ.asModuleEquiv h1
    have := congr_fun h1' 0
    simp at this
  have : Nontrivial (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := ⟨⟨⊥, ⊤, hbot_ne_top⟩⟩
  refine ⟨fun p => ?_⟩
  by_cases hp : p = ⊥
  · left; exact hp
  · right
    rw [eq_top_iff]
    intro x _
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hp
    have hy0' : ρ.asModuleEquiv y 0 ≠ 0 := by
      intro h0
      apply hy0
      apply ρ.asModuleEquiv.injective
      ext i
      fin_cases i
      simpa using h0
    have hsmul :
        (algebraMap ℂ (MonoidAlgebra ℂ G) (ρ.asModuleEquiv x 0 / ρ.asModuleEquiv y 0)) • y = x := by
      rw [algebraMap_smul]
      apply ρ.asModuleEquiv.injective
      ext i
      fin_cases i
      simp [div_mul_cancel₀ _ hy0']
    rw [← hsmul]
    exact p.smul_mem _ hy

/-- Every irreducible complex representation has positive degree. -/
@[category test, AMS 20]
theorem pos_of_mem_charDegrees {G : Type*} [Group G] [Fintype G] {d : ℕ}
    (hd : d ∈ charDegrees G) : 0 < d := by
  rcases hd with ⟨ρ, hρ⟩
  have hsimple : IsSimpleModule (MonoidAlgebra ℂ G) ρ.asModule :=
    (Representation.irreducible_iff_isSimpleModule_asModule ρ).mp hρ
  by_contra h
  have hd0 : d = 0 := by omega
  subst hd0
  have hnt : Nontrivial (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := hsimple.toNontrivial
  have hsub : Subsingleton (Submodule (MonoidAlgebra ℂ G) ρ.asModule) := by
    refine ⟨fun a b => ?_⟩
    ext x
    have hx : x = 0 := by
      apply ρ.asModuleEquiv.injective
      ext i
      exact Fin.elim0 i
    subst hx
    simp [a.zero_mem, b.zero_mem]
  exact false_of_nontrivial_of_subsingleton (Submodule (MonoidAlgebra ℂ G) ρ.asModule)

/-- For any finite abelian group $G$, every irreducible complex representation has degree $1$,
so $\operatorname{cd}(G) = \{1\}$. -/
@[category test, AMS 20]
theorem charDegrees_commGroup (G : Type*) [CommGroup G] [Fintype G] :
    charDegrees G = {1} := by
  ext d
  simp only [Set.mem_singleton_iff]
  constructor
  · rintro ⟨ρ, hρ⟩
    have : ρ.IsIrreducible := hρ
    have h1 : Module.finrank ℂ (Fin d → ℂ) = 1 :=
      Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := ρ)
    simpa [Module.finrank_pi_fintype] using h1
  · rintro rfl
    exact one_mem_charDegrees G

/-- For any finite abelian group $G$, $\rho(G) = 0$ and $\sigma(G) = 0$. -/
@[category test, AMS 20]
theorem rho_and_sigma_commGroup (G : Type*) [CommGroup G] [Fintype G] :
    rho G = 0 ∧ sigma G = 0 := by
  have hcd := charDegrees_commGroup G
  have hrhoSet : rhoSet G = ∅ := by
    ext p
    simp only [rhoSet, hcd, Set.mem_ofPred_eq, Set.mem_singleton_iff, exists_eq_left,
      Set.mem_empty_iff_false, iff_false, not_and]
    intro hp
    exact hp.not_dvd_one
  have hsigmaSet : {k : ℕ | ∃ d ∈ charDegrees G, d.primeFactors.card = k} = {0} := by
    ext k
    simp [hcd, eq_comm]
  constructor
  · simp [rho, hrhoSet]
  · simp [sigma, hsigmaSet]

/-- Huppert's $\rho$–$\sigma$ conjecture holds for every finite abelian group $G$. -/
@[category test, AMS 20]
theorem huppert_rho_sigma_commGroup (G : Type*) [CommGroup G] [Fintype G] :
    rho G ≤ 2 * sigma G := by
  obtain ⟨hr, hs⟩ := rho_and_sigma_commGroup G
  simp [hr, hs]

end HuppertRhoSigmaConjecture
