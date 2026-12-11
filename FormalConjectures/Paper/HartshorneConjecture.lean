/-
Copyright 2025 The Formal Conjectures Authors.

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
public import FormalConjecturesForMathlib.AlgebraicGeometry.ProjectiveSpace
public import FormalConjecturesForMathlib.AlgebraicGeometry.VectorBundle

/-! # Hartshorne's conjecture on Vector Bundles

*References:*
* [Har1974] R. Hartshorne, [Varieties of small codimension in projective space](https://projecteuclid.org/journals/bulletin-of-the-american-mathematical-society-new-series/volume-80/issue-6/Varieties-of-small-codimension-in-projective-space/bams/1183535999.full).
* [MO2010] [Evidences on Hartshorne's conjecture? References?](https://mathoverflow.net/questions/13990/evidences-on-hartshornes-conjecture-references)
-/

@[expose] public section

open CategoryTheory Limits MvPolynomial AlgebraicGeometry

universe u
variable (S : Scheme.{u})

namespace AlgebraicGeometry.Scheme

/--
A vector bundle over a scheme `S` is a locally free $\mathcal{O}_S$-module of finite rank.
-/
structure VectorBundles where
  carrier : S.Modules
  rank : ℕ
  isLocallyFreeFiniteConstantRank : SheafOfModules.IsVectorBundleWithRank
    (J := Opens.grothendieckTopology S) carrier rank

instance (S : Scheme) : Coe S.VectorBundles S.Modules where
  coe 𝓕 := 𝓕.carrier

/--
Vector bundles form a category.
-/
instance : Category S.VectorBundles :=
  inferInstanceAs <| Category <| InducedCategory _ VectorBundles.carrier

def VectorBundles.toModule : S.VectorBundles ⥤ S.Modules where
  obj 𝓕 := 𝓕.carrier
  map f := f.hom

@[category API, AMS 14]
theorem hasFiniteCoproductsVectorBundles : HasFiniteCoproducts S.VectorBundles := by
  open ZeroObject in
  have : HasInitial S.VectorBundles := by
    let D₀ : (0 : S.Modules).FiniteRankVectorBundleData :=
      { OpensIndex := PUnit.{u + 1}
        opens := fun _ => ⊤
        coversTop := fun X =>
          (Opens.grothendieckTopology S).superset_covering
            (fun _ _ _ => ⟨PUnit.unit, ⟨homOfLE le_top⟩⟩)
            ((Opens.grothendieckTopology S).top_mem X)
        BasisIndex := fun _ => PEmpty.{u + 1}
        locallyFree := fun _ =>
          have : (SheafOfModules.overFunctor S.ringCatSheaf ⊤).Additive :=
            { map_add := fun {_ _ _ _} => rfl }
          IsInitial.uniqueUpToIso
            ((SheafOfModules.overFunctor S.ringCatSheaf ⊤).map_isZero
              (isZero_zero S.Modules)).isInitial
            (IsInitial.ofUniqueHom
              (fun M => (SheafOfModules.freeHomEquiv M).symm PEmpty.elim)
              (fun M _ => (SheafOfModules.freeHomEquiv M).injective (funext fun x => x.elim)))
        finite := fun _ => inferInstance }
    let init : S.VectorBundles :=
      { carrier := 0
        rank := 0
        isLocallyFreeFiniteConstantRank :=
          { exists_vector_bundle_data := ⟨D₀, fun _ => by simp [D₀]⟩ } }
    exact (IsInitial.ofUniqueHom (X := init)
      (fun 𝓕 => (⟨(isZero_zero S.Modules).to_ 𝓕.carrier⟩ : init ⟶ 𝓕))
      (fun _ _ => InducedCategory.hom_ext ((isZero_zero S.Modules).eq_of_src _ _))).hasInitial
  have : HasBinaryCoproducts S.VectorBundles :=
    ⟨fun F => by
      let 𝓕 := F.obj ⟨WalkingPair.left⟩
      let 𝓖 := F.obj ⟨WalkingPair.right⟩
      obtain ⟨D₁, hD₁⟩ := 𝓕.isLocallyFreeFiniteConstantRank.exists_vector_bundle_data
      obtain ⟨D₂, hD₂⟩ := 𝓖.isLocallyFreeFiniteConstantRank.exists_vector_bundle_data
      let D : (𝓕.carrier ⨿ 𝓖.carrier).FiniteRankVectorBundleData :=
        { OpensIndex := D₁.OpensIndex × D₂.OpensIndex
          opens := fun p => D₁.opens p.1 ⊓ D₂.opens p.2
          coversTop := fun X =>
            (Opens.grothendieckTopology S).transitive (D₁.coversTop X) _ fun Y _ ⟨i, ⟨g⟩⟩ =>
              (Opens.grothendieckTopology S).superset_covering
                (by
                  rintro Z h ⟨j, ⟨k⟩⟩
                  exact ⟨(i, j), ⟨homOfLE (le_inf (leOfHom (h ≫ g)) (leOfHom k))⟩⟩)
                (D₂.coversTop Y)
          BasisIndex := fun p => D₁.BasisIndex p.1 ⊕ D₂.BasisIndex p.2
          locallyFree := fun p =>
            let U := D₁.opens p.1 ⊓ D₂.opens p.2
            have : (SheafOfModules.overFunctor S.ringCatSheaf U).IsLeftAdjoint :=
              (SheafOfModules.overPushforwardOverAdj U).isLeftAdjoint
            let restrictIso {𝓜 : S.Modules} {V : TopologicalSpace.Opens S} {I : Type u}
                (f : U ⟶ V) (e : 𝓜.over V ≅ SheafOfModules.free I) :
                𝓜.over U ≅ SheafOfModules.free I :=
              ((SheafOfModules.overFunctorMap S.ringCatSheaf f).app 𝓜).symm ≪≫
              (SheafOfModules.overMap S.ringCatSheaf f).mapIso e ≪≫
              (SheafOfModules.mapFreeIso (SheafOfModules.overMap S.ringCatSheaf f) I
                (SheafOfModules.overMapUnitIso f).symm).symm
            (PreservesColimitPair.iso (SheafOfModules.overFunctor S.ringCatSheaf U)
              𝓕.carrier 𝓖.carrier).symm ≪≫
            coprod.mapIso
              (restrictIso (homOfLE inf_le_left) (D₁.locallyFree p.1))
              (restrictIso (homOfLE inf_le_right) (D₂.locallyFree p.2)) ≪≫
            SheafOfModules.freeSumIso (D₁.BasisIndex p.1) (D₂.BasisIndex p.2)
          finite := fun p => by
            have := D₁.finite p.1; have := D₂.finite p.2; infer_instance }
      let sumVB : S.VectorBundles :=
        { carrier := 𝓕.carrier ⨿ 𝓖.carrier
          rank := 𝓕.rank + 𝓖.rank
          isLocallyFreeFiniteConstantRank :=
            { exists_vector_bundle_data := ⟨D, fun p => by
                have := D₁.finite p.1; have := D₂.finite p.2
                exact Nat.card_sum.trans (by rw [hD₁ p.1, hD₂ p.2])⟩ } }
      have hc : IsColimit (BinaryCofan.mk (P := sumVB)
          (⟨coprod.inl⟩ : 𝓕 ⟶ sumVB) (⟨coprod.inr⟩ : 𝓖 ⟶ sumVB)) :=
        BinaryCofan.isColimitMk (fun s => ⟨coprod.desc s.inl.hom s.inr.hom⟩)
          (fun s => InducedCategory.hom_ext (coprod.inl_desc _ _))
          (fun s => InducedCategory.hom_ext (coprod.inr_desc _ _))
          (fun s m h₁ h₂ => InducedCategory.hom_ext (coprod.hom_ext
            (by dsimp; rw [coprod.inl_desc]; exact congrArg InducedCategory.Hom.hom h₁)
            (by dsimp; rw [coprod.inr_desc]; exact congrArg InducedCategory.Hom.hom h₂)))
      have : HasColimit (pair 𝓕 𝓖) := ⟨⟨_, hc⟩⟩
      exact hasColimit_of_iso (diagramIsoPair F)⟩
  exact hasFiniteCoproducts_of_has_binary_and_initial

instance : HasFiniteCoproducts S.VectorBundles :=
  hasFiniteCoproductsVectorBundles S

variable {S} in
/--
A splitting of a vector bundle `𝓕` is a non-trivial direct sum decomposition of `𝓕`.

The direct sum is taken in `S.Modules`, whose coproducts come from Mathlib, rather than in
`S.VectorBundles`, whose finite coproducts are only provided by the `sorry` above. This keeps
the statements below independent of that `sorry`; the two notions agree because the inclusion
of vector bundles into modules is fully faithful and a finite direct sum of vector bundles is a
vector bundle.
-/
structure VectorBundles.Splitting (𝓕 : S.VectorBundles) (ι : Type) [Fintype ι] [Nonempty ι] where
  components : ι → S.VectorBundles
  iso : 𝓕.carrier ≅ ∐ fun i ↦ (components i).carrier
  non_trivial : ∀ i, IsEmpty (components i ≅ 𝓕)

instance {S : Scheme} (𝓕 : S.VectorBundles) (ι : Type) [Fintype ι] [Nonempty ι] :
    CoeOut (𝓕.Splitting ι) (ι → S.VectorBundles) where
  coe s := s.components

-- TODO(lezeau): here we would really need some sanity checks and easier results.

/--
There are no indecomposable vector bundles of rank 2 on $\mathbb{P}^n$ for $n \ge 7$.
This is Conjecture 6.3 in [Har1974].
-/
@[category research open, AMS 14]
theorem harthshorne_conjecture (n : ℕ) (hn : 7 ≤ n)
    (𝓕 : VectorBundles ℙ(Fin (n + 1); Spec (.of ℂ)))
    (h𝓕 : 𝓕.rank = 2) :
    Nonempty (𝓕.Splitting (Fin 2)) := by
  sorry

end AlgebraicGeometry.Scheme
