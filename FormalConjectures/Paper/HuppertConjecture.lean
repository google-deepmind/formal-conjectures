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
# Huppert's conjecture

In 2000, Bertram Huppert [Hu00] conjectured that every finite non-abelian simple group $H$ is
essentially determined by its set $\operatorname{cd}(H)$ of complex irreducible character degrees:
if $G$ is any finite group with $\operatorname{cd}(G) = \operatorname{cd}(H)$, then
$G \cong H \times A$ for some finite abelian group $A$.

Huppert verified the conjecture for several families of sporadic and small simple groups in
[Hu00] and subsequent papers; it has since been verified for all sporadic groups, alternating
groups, and many families of finite simple groups of Lie type (including exceptional groups of
Lie type), but remains open in general.

*References:*
- [Hu00] B. Huppert, *Some simple groups which are determined by the set of their character
  degrees I*, Illinois J. Math. 44 (2000), no. 4, 828–842.
  [DOI](https://doi.org/10.1215/ijm/1255984718)
- [To24] H. P. Tong-Viet, *Huppert's Conjecture for finite simple exceptional groups of Lie type*,
  [arXiv:2405.07422](https://arxiv.org/abs/2405.07422) (2024).
-/

@[expose] public section

namespace HuppertConjecture

/--
The set $\operatorname{cd}(G)$ of degrees of finite-dimensional irreducible complex
representations (equivalently, complex irreducible characters) of a group $G$.
Since every $n$-dimensional complex vector space is isomorphic to $\mathbb{C}^n$, it suffices
to quantify over irreducible representations on `Fin n → ℂ`.
-/
def characterDegrees (G : Type*) [Group G] : Set ℕ :=
  {n : ℕ | ∃ ρ : Representation ℂ G (Fin n → ℂ), ρ.IsIrreducible}

/--
Zero is never an irreducible character degree, since an irreducible representation must be
non-trivial.
-/
@[category test, AMS 20]
theorem zero_not_mem_characterDegrees (G : Type*) [Group G] :
    0 ∉ characterDegrees G := by
  rintro ⟨ρ, hρ⟩
  have hsub : Subsingleton (Subrepresentation ρ) := by
    refine ⟨fun W₁ W₂ => ?_⟩
    ext x
    have hx : x = 0 := Subsingleton.elim x 0
    rw [hx]
    exact ⟨fun _ => W₂.toSubmodule.zero_mem, fun _ => W₁.toSubmodule.zero_mem⟩
  have : Nontrivial (Subrepresentation ρ) := inferInstance
  exact not_subsingleton (Subrepresentation ρ) hsub

/--
The trivial one-dimensional representation is irreducible, so $1 \in \operatorname{cd}(G)$ for
every group $G$.
-/
@[category test, AMS 20]
theorem one_mem_characterDegrees (G : Type*) [Group G] :
    1 ∈ characterDegrees G := by
  refine ⟨Representation.trivial ℂ G (Fin 1 → ℂ), ?_⟩
  refine
    { exists_pair_ne := ⟨⊥, ⊤, fun h => ?_⟩
      eq_bot_or_eq_top := fun W => ?_ }
  · have h' : (⊥ : Submodule ℂ (Fin 1 → ℂ)) = ⊤ := congr_arg Subrepresentation.toSubmodule h
    have h1 : (fun _ : Fin 1 => (1 : ℂ)) ∈ (⊥ : Submodule ℂ (Fin 1 → ℂ)) := h'.symm ▸ trivial
    simp only [Submodule.mem_bot] at h1
    exact one_ne_zero (congr_fun h1 0)
  · by_cases hW : W.toSubmodule = ⊥
    · left
      exact Subrepresentation.ext hW
    · right
      refine Subrepresentation.ext (eq_top_iff.mpr fun x _ => ?_)
      obtain ⟨v, hvW, hv0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW
      have hv_ne : v 0 ≠ 0 := by
        intro h0
        apply hv0
        ext i
        fin_cases i
        exact h0
      have hx : x = (x 0 / v 0) • v := by
        ext i
        fin_cases i
        simp [div_mul_cancel₀ _ hv_ne]
      rw [hx]
      exact W.toSubmodule.smul_mem (x 0 / v 0) hvW

/--
Every abelian group has $\operatorname{cd}(G) = \{1\}$.
-/
@[category test, AMS 20]
theorem characterDegrees_eq_singleton_one_of_commGroup (G : Type*) [CommGroup G] :
    characterDegrees G = {1} := by
  ext n
  constructor
  · rintro ⟨ρ, hρ⟩
    have hfin := Representation.IsIrreducible.finrank_eq_one_of_isMulCommutative (ρ := ρ)
    simpa [Module.finrank_fin_fun] using hfin
  · rintro rfl
    exact one_mem_characterDegrees G

/--
Pulling back an irreducible representation along a surjective group homomorphism preserves
irreducibility, hence $\operatorname{cd}(H) \subseteq \operatorname{cd}(G)$.
-/
@[category API, AMS 20]
theorem characterDegrees_subset_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    characterDegrees H ⊆ characterDegrees G := by
  rintro n ⟨ρ, hρ⟩
  refine ⟨ρ.comp f, ?_⟩
  let iso : Subrepresentation (ρ.comp f) ≃o Subrepresentation ρ :=
    { toFun := fun W =>
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun h x hx => by
            obtain ⟨g, rfl⟩ := hf h
            exact W.apply_mem_toSubmodule g hx }
      invFun := fun W =>
        { toSubmodule := W.toSubmodule
          apply_mem_toSubmodule := fun g x hx => W.apply_mem_toSubmodule (f g) hx }
      left_inv := fun W => by ext; rfl
      right_inv := fun W => by ext; rfl
      map_rel_iff' := Iff.rfl }
  exact (OrderIso.isSimpleOrder_iff iso).mpr hρ

/--
Isomorphic groups have the same set of irreducible character degrees.
-/
@[category API, AMS 20]
theorem characterDegrees_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    characterDegrees G = characterDegrees H :=
  Set.Subset.antisymm
    (characterDegrees_subset_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (characterDegrees_subset_of_surjective e.toMonoidHom e.surjective)

/--
For any groups $G$ and $H$, $\operatorname{cd}(G) \subseteq \operatorname{cd}(G \times H)$.
-/
@[category test, AMS 20]
theorem characterDegrees_subset_prod_left (G H : Type*) [Group G] [Group H] :
    characterDegrees G ⊆ characterDegrees (G × H) :=
  characterDegrees_subset_of_surjective (MonoidHom.fst G H) Prod.fst_surjective

/--
**Huppert's conjecture** [Hu00].
Let $H$ be a finite non-abelian simple group and let $G$ be a finite group with
$\operatorname{cd}(G) = \operatorname{cd}(H)$. Then $G \cong H \times A$ for some finite
abelian group $A$.
-/
@[category research open, AMS 20]
theorem huppert_conjecture
    {G H : Type*} [Group G] [Group H] [Finite G] [Finite H]
    [IsSimpleGroup H] (hH : ¬ IsMulCommutative H)
    (hcd : characterDegrees G = characterDegrees H) :
    ∃ (A : Type) (_ : CommGroup A) (_ : Finite A), Nonempty (G ≃* H × A) := by
  sorry

end HuppertConjecture
