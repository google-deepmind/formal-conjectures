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
# Ivanov's conjecture on virtual first Betti numbers

Let $\Sigma_g$ be a closed orientable surface of genus $g$, and let $\mathrm{Mod}(\Sigma_g)$ be
its mapping class group, defined as the quotient of orientation-preserving self-homeomorphisms of
$\Sigma_g$ by isotopy. Ivanov's conjecture for closed surfaces asserts that if $g \ge 3$, then
every finite-index subgroup of $\mathrm{Mod}(\Sigma_g)$ has finite abelianization. Equivalently,
no finite-index subgroup admits a nontrivial homomorphism to $\mathbb{Z}$.

The conjecture fails for $g \le 2$: $\mathrm{Mod}(\Sigma_1) \cong \mathrm{SL}_2(\mathbb{Z})$ is
virtually free, and $\mathrm{Mod}(\Sigma_2)$ has finite-index subgroups with infinite
abelianization. For $g \ge 3$ the mapping class group itself is perfect, and finite-index
subgroups containing the Torelli group or the Johnson kernel have finite abelianization. Note that
a November 2026 preprint of Fu [Fu26, Corollary 1.2] refutes the genus-$3$ case with a marked point
($\Sigma_{3,1}$), whereas the closed genus-$3$ case (and all closed surfaces of genus $g \ge 3$)
remains open; see [Ho26, Question 1.1 and Remark 1.2]. We state the open closed-surface conjecture
here.

*References:*
- [Iv06] N. V. Ivanov, *Fifteen problems about the mapping class groups*, Problems on Mapping
  Class Groups and Related Topics, Proc. Sympos. Pure Math. **74**, AMS, 2006, 71–80.
- [Po78] J. Powell, *Two theorems on the mapping class group of a surface*, Proc. Amer. Math.
  Soc. **68** (1978), 347–350.
- [Pu10] A. Putman, *A note on the abelianizations of finite-index subgroups of the mapping class
  group*, Proc. Amer. Math. Soc. **138** (2010), 753–758.
- [PW13] A. Putman and B. Wieland, *Abelian quotients of subgroups of the mapping class group and
  higher Prym representations*, J. Lond. Math. Soc. (2) **88** (2013), 79–96.
- [Fu26] Y. Fu, *On the (in)finiteness of fixed characters in genus $3$*, 2026.
  arXiv:2611.06357, Corollary 1.2.
- [Ho26] A. Holden, *Virtual abelianizations of mapping class groups via handlebody groups*, 2026.
  arXiv:2612.34845, Question 1.1 and Remark 1.2.
-/

@[expose] public section

open CategoryTheory

namespace IvanovVirtualBettiConjecture

/-- A group has finite abelianization. -/
def HasFiniteAbelianization (G : Type*) [Group G] : Prop :=
  Finite (Group.Abelianization G)

/-- Every finite-index subgroup has finite abelianization. -/
def HasVanishingVirtualFirstBetti (G : Type*) [Group G] : Prop :=
  ∀ H : Subgroup G, H.FiniteIndex → HasFiniteAbelianization H

/-- Every homomorphism to $\mathbb{Z}$ is trivial. -/
def HasNoNontrivialIntHom (G : Type*) [Group G] : Prop :=
  ∀ f : G →* Multiplicative ℤ, f = 1

/-- Second integral singular homology $H_2(X; \mathbb{Z})$ of a topological space. -/
noncomputable abbrev H2Z (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- First rational singular homology $H_1(X; \mathbb{Q})$ of a topological space. -/
noncomputable abbrev H1Q (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

/-- A closed orientable topological surface of genus `g`, with orientability and genus tied to its
singular homology groups $H_2(\Sigma; \mathbb{Z}) \cong \mathbb{Z}$ and
$\dim_{\mathbb{Q}} H_1(\Sigma; \mathbb{Q}) = 2g$. -/
structure ClosedOrientableSurface (g : ℕ) where
  carrier : Type
  [topology : TopologicalSpace carrier]
  [t2 : T2Space carrier]
  [compact : CompactSpace carrier]
  [connected : PathConnectedSpace carrier]
  [charted : ChartedSpace (EuclideanSpace ℝ (Fin 2)) carrier]
  orientable : Nonempty (H2Z carrier ≃ₗ[ℤ] ℤ)
  genus_eq : Module.finrank ℚ (H1Q carrier) = 2 * g

attribute [instance] ClosedOrientableSurface.topology ClosedOrientableSurface.t2
  ClosedOrientableSurface.compact ClosedOrientableSurface.connected
  ClosedOrientableSurface.charted

/-- The group of self-homeomorphisms of a topological space, under function composition
`(f * g) x = f (g x)`. -/
@[ext]
structure HomeoGroup (X : Type) [TopologicalSpace X] where
  toHomeomorph : X ≃ₜ X

instance {X : Type} [TopologicalSpace X] : Group (HomeoGroup X) where
  mul f g := ⟨g.toHomeomorph.trans f.toHomeomorph⟩
  one := ⟨Homeomorph.refl X⟩
  inv f := ⟨f.toHomeomorph.symm⟩
  mul_assoc f g h := by
    cases f; cases g; cases h
    ext x; rfl
  one_mul f := by
    cases f; ext x; rfl
  mul_one f := by
    cases f; ext x; rfl
  inv_mul_cancel f := by
    cases f with
    | mk h => ext x; exact h.symm_apply_apply x

/-- The continuous map induced by a self-homeomorphism in `TopCat`. -/
def HomeoGroup.toTopHom {X : Type} [TopologicalSpace X] (f : HomeoGroup X) :
    TopCat.of X ⟶ TopCat.of X :=
  TopCat.ofHom ⟨f.toHomeomorph, f.toHomeomorph.continuous⟩

/-- The induced automorphism on $H_2(X; \mathbb{Z})$. -/
noncomputable def HomeoGroup.mapH2 {X : Type} [TopologicalSpace X] (f : HomeoGroup X) :
    H2Z X ⟶ H2Z X :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map f.toTopHom

/-- The subgroup of orientation-preserving self-homeomorphisms of a closed orientable surface
(those acting as the identity on $H_2(\Sigma; \mathbb{Z}) \cong \mathbb{Z}$). -/
noncomputable def HomeoPlus {g : ℕ} (S : ClosedOrientableSurface g) :
    Subgroup (HomeoGroup S.carrier) where
  carrier := {f | f.mapH2 = 𝟙 (H2Z S.carrier)}
  one_mem' := by
    change HomeoGroup.mapH2 (1 : HomeoGroup S.carrier) = 𝟙 _
    unfold HomeoGroup.mapH2 HomeoGroup.toTopHom
    have : TopCat.ofHom ⟨(1 : HomeoGroup S.carrier).toHomeomorph,
        (1 : HomeoGroup S.carrier).toHomeomorph.continuous⟩ = 𝟙 (TopCat.of S.carrier) := rfl
    rw [this, CategoryTheory.Functor.map_id]
  mul_mem' := by
    intro f h hf hh
    change (f * h).mapH2 = 𝟙 _
    have hcomp : (f * h).toTopHom = CategoryTheory.CategoryStruct.comp h.toTopHom f.toTopHom := rfl
    unfold HomeoGroup.mapH2
    rw [hcomp, CategoryTheory.Functor.map_comp]
    change CategoryTheory.CategoryStruct.comp h.mapH2 f.mapH2 = 𝟙 _
    rw [hh, hf, CategoryTheory.Category.id_comp]
  inv_mem' := by
    intro f hf
    change f⁻¹.mapH2 = 𝟙 _
    have hcomp : (f⁻¹ * f).toTopHom = CategoryTheory.CategoryStruct.comp f.toTopHom f⁻¹.toTopHom := rfl
    have hid : (f⁻¹ * f).mapH2 = 𝟙 (H2Z S.carrier) := by
      rw [inv_mul_cancel]
      change HomeoGroup.mapH2 (1 : HomeoGroup S.carrier) = 𝟙 _
      unfold HomeoGroup.mapH2 HomeoGroup.toTopHom
      have : TopCat.ofHom ⟨(1 : HomeoGroup S.carrier).toHomeomorph,
          (1 : HomeoGroup S.carrier).toHomeomorph.continuous⟩ = 𝟙 (TopCat.of S.carrier) := rfl
      rw [this, CategoryTheory.Functor.map_id]
    have hmul : (f⁻¹ * f).mapH2 = CategoryTheory.CategoryStruct.comp f.mapH2 f⁻¹.mapH2 := by
      unfold HomeoGroup.mapH2
      rw [hcomp, CategoryTheory.Functor.map_comp]
    rw [hmul, hf, CategoryTheory.Category.id_comp] at hid
    exact hid

/-- A self-homeomorphism is isotopic to the identity via a continuous family of homeomorphisms. -/
def IsIsotopicToId {X : Type} [TopologicalSpace X] (f : HomeoGroup X) : Prop :=
  ∃ H : ℝ → X ≃ₜ X,
    Continuous (fun p : ℝ × X => H p.1 p.2) ∧
    Continuous (fun p : ℝ × X => (H p.1).symm p.2) ∧
    H 0 = Homeomorph.refl X ∧
    H 1 = f.toHomeomorph

/-- The normal subgroup of orientation-preserving self-homeomorphisms isotopic to the identity. -/
noncomputable def IsotopicToId {g : ℕ} (S : ClosedOrientableSurface g) :
    Subgroup (HomeoPlus S) where
  carrier := {f | IsIsotopicToId f.1}
  one_mem' :=
    ⟨fun _ => Homeomorph.refl S.carrier, continuous_snd, continuous_snd, rfl, rfl⟩
  mul_mem' := by
    rintro ⟨f, hf⟩ ⟨h, hh⟩ ⟨Hf, hfc, hfci, hf0, hf1⟩ ⟨Hh, hhc, hhci, hh0, hh1⟩
    refine ⟨fun t => (Hh t).trans (Hf t), ?_, ?_, ?_, ?_⟩
    · exact hfc.comp (continuous_fst.prodMk hhc)
    · exact hhci.comp (continuous_fst.prodMk hfci)
    · ext x; simp [hf0, hh0]
    · ext x; simp [hf1, hh1]; rfl
  inv_mem' := by
    rintro ⟨f, hf⟩ ⟨H, hc, hci, h0, h1⟩
    refine ⟨fun t => (H t).symm, hci, hc, ?_, ?_⟩
    · ext x; simp [h0]
    · ext x; simp [h1]; rfl

instance {g : ℕ} (S : ClosedOrientableSurface g) : (IsotopicToId S).Normal where
  conj_mem := by
    rintro ⟨f, hf⟩ ⟨H, hc, hci, h0, h1⟩ ⟨k, hk⟩
    refine ⟨fun t => k.toHomeomorph.symm.trans ((H t).trans k.toHomeomorph), ?_, ?_, ?_, ?_⟩
    · exact k.toHomeomorph.continuous.comp
        (hc.comp (continuous_fst.prodMk (k.toHomeomorph.symm.continuous.comp continuous_snd)))
    · exact k.toHomeomorph.continuous.comp
        (hci.comp (continuous_fst.prodMk (k.toHomeomorph.symm.continuous.comp continuous_snd)))
    · ext x; simp [h0]
    · ext x; simp [h1]; rfl

/-- The mapping class group $\mathrm{Mod}(\Sigma) = \mathrm{Homeo}^+(\Sigma) / \mathrm{Homeo}_0(\Sigma)$
of a closed orientable surface. -/
abbrev MappingClassGroup {g : ℕ} (S : ClosedOrientableSurface g) : Type :=
  HomeoPlus S ⧸ IsotopicToId S

/-- Every finite group has finite abelianization. -/
@[category test, AMS 20 57]
theorem hasFiniteAbelianization_of_finite (G : Type*) [Group G] [Finite G] :
    HasFiniteAbelianization G := by
  dsimp [HasFiniteAbelianization]
  infer_instance

/-- Every finite group has vanishing virtual first Betti number. -/
@[category test, AMS 20 57]
theorem hasVanishingVirtualFirstBetti_of_finite (G : Type*) [Group G] [Finite G] :
    HasVanishingVirtualFirstBetti G := by
  intro H _
  have : Finite H := inferInstance
  exact hasFiniteAbelianization_of_finite H

/-- A finite subgroup of $\mathbb{Z}$ is trivial. -/
@[category API, AMS 20 57]
theorem finite_subgroup_multiplicative_int_eq_bot
    (H : Subgroup (Multiplicative ℤ)) [Finite H] : H = ⊥ := by
  ext x
  constructor
  · intro hx
    have hfin : IsOfFinOrder (⟨x, hx⟩ : H) := isOfFinOrder_of_finite _
    obtain ⟨n, hn, hpow⟩ := hfin.exists_pow_eq_one
    have hxpow : x ^ n = 1 := congrArg Subtype.val hpow
    have hmul : n • Multiplicative.toAdd x = 0 := by
      have hto := congrArg Multiplicative.toAdd hxpow
      rwa [toAdd_pow, toAdd_one] at hto
    have hmul' : (n : ℤ) * Multiplicative.toAdd x = 0 := by
      simpa [nsmul_eq_mul] using hmul
    have hx0 : Multiplicative.toAdd x = 0 :=
      (mul_eq_zero.mp hmul').resolve_left (by exact_mod_cast hn.ne')
    exact Multiplicative.toAdd.injective (by simpa using hx0)
  · intro hx
    simp_all

/-- If a group has finite abelianization, then every homomorphism to $\mathbb{Z}$ is trivial. -/
@[category test, AMS 20 57]
theorem hom_int_trivial_of_hasFiniteAbelianization {G : Type*} [Group G]
    (hG : HasFiniteAbelianization G) : HasNoNontrivialIntHom G := by
  intro f
  have : Finite (Group.Abelianization G) := hG
  let f' : Group.Abelianization G →* Multiplicative ℤ := Group.Abelianization.lift f
  have hrange : Finite f'.range := Finite.of_surjective f'.rangeRestrict f'.rangeRestrict_surjective
  have hbot : f'.range = ⊥ := finite_subgroup_multiplicative_int_eq_bot f'.range
  ext x
  have hx : f x ∈ f'.range := ⟨Group.Abelianization.of x, Group.Abelianization.lift_apply_of f x⟩
  have : f x = 1 := by
    simpa [hbot] using hx
  simpa using this

/-- The infinite cyclic group does not have vanishing virtual first Betti number. -/
@[category test, AMS 20 57]
theorem not_hasVanishingVirtualFirstBetti_int :
    ¬ HasVanishingVirtualFirstBetti (Multiplicative ℤ) := by
  intro h
  have htop : HasFiniteAbelianization (⊤ : Subgroup (Multiplicative ℤ)) :=
    h ⊤ inferInstance
  have : Finite (Group.Abelianization (⊤ : Subgroup (Multiplicative ℤ))) := htop
  let e := Group.Abelianization.equivOfComm (H := (⊤ : Subgroup (Multiplicative ℤ)))
  have : Finite (⊤ : Subgroup (Multiplicative ℤ)) :=
    Finite.of_equiv _ e.symm.toEquiv
  have : Infinite (⊤ : Subgroup (Multiplicative ℤ)) :=
    Infinite.of_injective
      (fun n : ℤ => (⟨Multiplicative.ofAdd n, Subgroup.mem_top _⟩ :
        (⊤ : Subgroup (Multiplicative ℤ))))
      fun a b hab => by
        simpa using congrArg
          (fun x : (⊤ : Subgroup (Multiplicative ℤ)) => Multiplicative.toAdd x.1) hab
  exact not_finite (⊤ : Subgroup (Multiplicative ℤ))

/-- Vanishing of the virtual first Betti number passes to finite-index subgroups. -/
@[category test, AMS 20 57]
theorem hasVanishingVirtualFirstBetti_subgroup {G : Type*} [Group G]
    (hG : HasVanishingVirtualFirstBetti G) (H : Subgroup G) [H.FiniteIndex] :
    HasVanishingVirtualFirstBetti H := by
  intro K hK
  have hKindex : K.index ≠ 0 := hK.index_ne_zero
  have hHindex : H.index ≠ 0 := Subgroup.index_ne_zero
  have hmap : (K.map H.subtype).FiniteIndex := by
    refine ⟨?_⟩
    rw [Subgroup.index_map_subtype]
    exact mul_ne_zero hKindex hHindex
  have hfin : HasFiniteAbelianization (K.map H.subtype) := hG _ hmap
  have : Finite (Group.Abelianization (K.map H.subtype)) := hfin
  let e : K ≃* K.map H.subtype :=
    Subgroup.equivMapOfInjective K H.subtype H.subtype_injective
  exact Finite.of_equiv _ e.abelianizationCongr.symm.toEquiv

/--
**Ivanov's conjecture for closed surfaces of genus $g \ge 3$.**

For a closed orientable surface $\Sigma_g$ of genus $g \ge 3$ (including the open closed
genus-$3$ case), every finite-index subgroup of the mapping class group $\mathrm{Mod}(\Sigma_g)$
has finite abelianization.
-/
@[category research open, AMS 20 57]
theorem ivanov_virtual_betti_conjecture (g : ℕ) (hg : 3 ≤ g) (S : ClosedOrientableSurface g) :
    HasVanishingVirtualFirstBetti (MappingClassGroup S) := by
  sorry

end IvanovVirtualBettiConjecture
