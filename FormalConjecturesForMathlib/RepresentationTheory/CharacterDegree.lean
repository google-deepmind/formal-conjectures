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

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.RepresentationTheory.FDRep
public import Mathlib.RepresentationTheory.Irreducible

@[expose] public section

/-!
# Character degrees

`Group.characterDegrees G` is the set of degrees of irreducible complex characters of `G`:
the dimensions of simple finite-dimensional complex representations of `G`.
`Group.maxCharacterDegree G` is the largest such degree.
-/

namespace Group

open CategoryTheory

/-- The set of degrees of simple finite-dimensional complex representations of `G`. -/
def characterDegrees (G : Type*) [Group G] : Set ℕ :=
  {d : ℕ | ∃ V : FDRep ℂ G, Simple V ∧ Module.finrank ℂ V = d}

/-- The largest dimension of a simple finite-dimensional complex representation of `G`. -/
noncomputable def maxCharacterDegree (G : Type*) [Group G] : ℕ :=
  sSup (characterDegrees G)

private lemma fdrep_hom_injective {G : Type*} [Group G] {W V : FDRep ℂ G} (f : W ⟶ V) [Mono f] :
    Function.Injective f.hom.hom.hom := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  let K : Submodule ℂ W := LinearMap.ker f.hom.hom.hom
  have hK_inv : ∀ g : G, ∀ x ∈ K, W.ρ g x ∈ K := by
    intro g x hx
    change f.hom.hom.hom (W.ρ g x) = 0
    have hc := congr_arg (fun m : W.V ⟶ V.V => m.hom.hom x) (f.comm g)
    change f.hom.hom.hom (W.ρ g x) = V.ρ g (f.hom.hom.hom x) at hc
    rw [hc, hx, map_zero]
  let ρK : Representation ℂ G K :=
    { toFun := fun g => (W.ρ g).restrict (hK_inv g)
      map_one' := by ext ⟨x, hx⟩; simp
      map_mul' := fun g₁ g₂ => by ext ⟨x, hx⟩; simp }
  let WK : FDRep ℂ G := FDRep.of ρK
  let inc : WK ⟶ W :=
    { hom := FGModuleCat.ofHom K.subtype
      comm := fun g => by ext ⟨x, hx⟩; rfl }
  have hcomp : inc ≫ f = 0 ≫ f := by
    ext ⟨x, hx⟩
    simp [inc]; exact LinearMap.mem_ker.mp hx
  have hinc0 : inc = 0 := (cancel_mono f).mp hcomp
  exact congr_arg (fun m : WK ⟶ W => m.hom.hom.hom ⟨w, hw⟩) hinc0

private lemma fdrep_isIso_of_bijective {G : Type*} [Group G] {W V : FDRep ℂ G} (f : W ⟶ V)
    (hbij : Function.Bijective f.hom.hom.hom) : IsIso f := by
  let e : W ≃ₗ[ℂ] V := LinearEquiv.ofBijective f.hom.hom.hom hbij
  refine ⟨⟨{ hom := FGModuleCat.ofHom e.symm.toLinearMap, comm := fun g => ?_ }, ?_, ?_⟩⟩
  · ext v
    apply e.injective
    have hc := congr_arg (fun m : W.V ⟶ V.V => m.hom.hom (e.symm v)) (f.comm g)
    change f.hom.hom.hom (e.symm (V.ρ g v)) = f.hom.hom.hom (W.ρ g (e.symm v))
    change f.hom.hom.hom (W.ρ g (e.symm v)) = V.ρ g (f.hom.hom.hom (e.symm v)) at hc
    rw [hc]
    change e (e.symm (V.ρ g v)) = V.ρ g (e (e.symm v))
    simp
  · ext w
    exact e.symm_apply_apply w
  · ext v
    exact e.apply_symm_apply v

/-- Zero is never an irreducible character degree, since a simple representation is non-zero. -/
theorem zero_not_mem_characterDegrees (G : Type*) [Group G] : 0 ∉ characterDegrees G := by
  rintro ⟨V, hV, h0⟩
  have : Subsingleton V := Module.finrank_zero_iff.mp h0
  have hid : (𝟙 V : V ⟶ V) = 0 := by
    ext x
    exact Subsingleton.elim _ _
  exact (hV.mono_isIso_iff_nonzero (𝟙 V)).mp inferInstance hid

/-- The trivial one-dimensional representation is simple, so `1 ∈ characterDegrees G`. -/
theorem one_mem_characterDegrees (G : Type*) [Group G] : 1 ∈ characterDegrees G := by
  let V : FDRep ℂ G := FDRep.of (Representation.trivial ℂ G ℂ)
  have hfinV : Module.finrank ℂ V = 1 := Module.finrank_self ℂ
  refine ⟨V, ⟨fun {W} f hf => ?_⟩, hfinV⟩
  have hinj : Function.Injective f.hom.hom.hom := fdrep_hom_injective f
  have hle : Module.finrank ℂ W ≤ 1 := by
    rw [← hfinV]
    exact LinearMap.finrank_le_finrank_of_injective hinj
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle with h0 | h1
  · have : Subsingleton W := Module.finrank_zero_iff.mp h0
    have hf0 : f = 0 := by
      ext w
      have hw : w = 0 := Subsingleton.elim w 0
      subst hw
      exact map_zero f.hom.hom.hom
    refine ⟨fun hiso => ?_, fun hne => (hne hf0).elim⟩
    intro _
    have h01 : (0 : V ⟶ V) = 𝟙 V := calc
      (0 : V ⟶ V) = inv f ≫ 0 := Limits.comp_zero.symm
      _ = inv f ≫ f := (congr_arg (inv f ≫ ·) hf0).symm
      _ = 𝟙 V := IsIso.inv_hom_id f
    exact one_ne_zero (congr_arg (fun m : V ⟶ V => m.hom.hom.hom (1 : ℂ)) h01).symm
  · have hbij : Function.Bijective f.hom.hom.hom :=
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by rw [h1, hfinV])).mp hinj⟩
    have hiso : IsIso f := fdrep_isIso_of_bijective f hbij
    refine ⟨fun _ hf0 => ?_, fun _ => hiso⟩
    have h01 : (0 : V ⟶ V) = 𝟙 V := calc
      (0 : V ⟶ V) = inv f ≫ 0 := Limits.comp_zero.symm
      _ = inv f ≫ f := (congr_arg (inv f ≫ ·) hf0).symm
      _ = 𝟙 V := IsIso.inv_hom_id f
    exact one_ne_zero (congr_arg (fun m : V ⟶ V => m.hom.hom.hom (1 : ℂ)) h01).symm

/-- Pulling back a simple finite-dimensional representation along a surjective group homomorphism
preserves simplicity, so `characterDegrees H ⊆ characterDegrees G`. -/
theorem characterDegrees_subset_of_surjective {G H : Type*} [Group G] [Group H]
    (f : G →* H) (hf : Function.Surjective f) :
    characterDegrees H ⊆ characterDegrees G := by
  rintro d ⟨V, hV, rfl⟩
  let V' : FDRep ℂ G := FDRep.of (V.ρ.comp f)
  refine ⟨V', ⟨fun {W} g hg => ?_⟩, rfl⟩
  have hinj : Function.Injective g.hom.hom.hom := fdrep_hom_injective g
  let S : Submodule ℂ V := LinearMap.range g.hom.hom.hom
  have hS_inv : ∀ h : H, ∀ v ∈ S, V.ρ h v ∈ S := by
    rintro h _ ⟨w, rfl⟩
    obtain ⟨x, rfl⟩ := hf h
    refine ⟨W.ρ x w, ?_⟩
    exact congr_arg (fun m : W.V ⟶ V'.V => m.hom.hom w) (g.comm x)
  let ρS : Representation ℂ H S :=
    { toFun := fun h => (V.ρ h).restrict (hS_inv h)
      map_one' := by ext ⟨v, hv⟩; simp
      map_mul' := fun h₁ h₂ => by ext ⟨v, hv⟩; simp }
  let WS : FDRep ℂ H := FDRep.of ρS
  let inc : WS ⟶ V :=
    { hom := FGModuleCat.ofHom S.subtype
      comm := fun h => by ext ⟨v, hv⟩; rfl }
  have hmono_inc : Mono inc := by
    refine ⟨fun {Z} a b hab => ?_⟩
    ext z
    exact congr_arg (fun m : Z ⟶ V => m.hom.hom.hom z) hab
  constructor
  · intro hiso hg0
    have hV0 : (𝟙 V : V ⟶ V) = 0 := by
      have h01 : (0 : V' ⟶ V') = 𝟙 V' := calc
        (0 : V' ⟶ V') = inv g ≫ 0 := Limits.comp_zero.symm
        _ = inv g ≫ g := (congr_arg (inv g ≫ ·) hg0).symm
        _ = 𝟙 V' := IsIso.inv_hom_id g
      ext v
      exact (congr_arg (fun m : V' ⟶ V' => m.hom.hom.hom v) h01).symm
    exact (hV.mono_isIso_iff_nonzero (𝟙 V)).mp inferInstance hV0
  · intro hg_ne
    have hinc_ne : inc ≠ 0 := by
      intro hinc0
      apply hg_ne
      ext w
      exact congr_arg (fun m : WS ⟶ V => m.hom.hom.hom ⟨g.hom.hom.hom w, ⟨w, rfl⟩⟩) hinc0
    have hiso_inc : IsIso inc := (hV.mono_isIso_iff_nonzero inc).mpr hinc_ne
    have hsurj_inc : Function.Surjective inc.hom.hom.hom := by
      intro v
      refine ⟨(inv inc).hom.hom.hom v, ?_⟩
      have hcomp : inv inc ≫ inc = 𝟙 V := IsIso.inv_hom_id inc
      exact congr_arg (fun m : V ⟶ V => m.hom.hom.hom v) hcomp
    have hsurj : Function.Surjective g.hom.hom.hom := by
      intro v
      obtain ⟨⟨_, w, rfl⟩, rfl⟩ := hsurj_inc v
      exact ⟨w, rfl⟩
    exact fdrep_isIso_of_bijective g ⟨hinj, hsurj⟩

/-- Isomorphic groups have the same set of irreducible character degrees. -/
theorem characterDegrees_congr {G H : Type*} [Group G] [Group H] (e : G ≃* H) :
    characterDegrees G = characterDegrees H :=
  Set.Subset.antisymm
    (characterDegrees_subset_of_surjective e.symm.toMonoidHom e.symm.surjective)
    (characterDegrees_subset_of_surjective e.toMonoidHom e.surjective)

/-- For any groups `G` and `H`, `characterDegrees G ⊆ characterDegrees (G × H)`. -/
theorem characterDegrees_subset_prod_left (G H : Type*) [Group G] [Group H] :
    characterDegrees G ⊆ characterDegrees (G × H) :=
  characterDegrees_subset_of_surjective (MonoidHom.fst G H) Prod.fst_surjective

/-- For any finite abelian group $G$, every irreducible complex representation has degree $1$,
so $\operatorname{cd}(G) = \{1\}$. -/
theorem charDegrees_commGroup (G : Type*) [CommGroup G] [Fintype G] :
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

end Group
