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
# The Putman–Wieland conjecture

Let $\Sigma_g$ be a closed orientable surface of genus $g$, and let $p : \widetilde{\Sigma} \to \Sigma_g$
be a finite unramified covering space. Orientation-preserving self-homeomorphisms of $\Sigma_g$
that lift to $\widetilde{\Sigma}$ act on the rational first homology $H_1(\widetilde{\Sigma}; \mathbb{Q})$
via their lifts; this is the higher Prym representation associated to $p$.

Putman and Wieland [PW13, Conjecture 1.2] originally conjectured that for $g \ge 2$ and $n \ge 0$
punctures, no nonzero homology class in $H_1(\widetilde{\Sigma}; \mathbb{Q})$ has a finite orbit
under the higher Prym representation. The case $g = 2$ was disproved by Marković [Mar22] in 2022,
and the case $g = 3$ was disproved by Fu [Fu26, Theorem 1.1], who constructs a degree-$81$
counterexample in genus $g = 3$. This file formalizes the closed-surface case $n = 0$ for
$g \ge 4$, which remains open.

*References:*
- [PW13] A. Putman and B. Wieland, *Abelian quotients of subgroups of the mapping class group and
  higher Prym representations*, J. Lond. Math. Soc. (2) **88** (2013), 79–96, Conjecture 1.2.
- [Fu26] Y. Fu, *On the (in)finiteness of fixed characters in genus $3$*, 2026.
  arXiv:2611.06357, Theorem 1.1.
- [Mar22] V. Marković, *Unramified correspondences and virtual properties of mapping class
  groups*, Bull. Lond. Math. Soc. **54** (2022), 2324--2337.
-/

@[expose] public section

open CategoryTheory

namespace PutmanWielandConjecture

/-- A vector has finite orbit when its orbit under the representation is a finite set. -/
def HasFiniteOrbit {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) (v : V) : Prop :=
  (Set.range fun γ : Γ => ρ γ v).Finite

/-- No nonzero vector has a finite orbit. -/
def HasNoNonzeroFiniteOrbit {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) : Prop :=
  ∀ v : V, HasFiniteOrbit ρ v → v = 0

/-- The stabilizer of a vector under a rational representation. -/
def orbitStabilizer {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) (v : V) : Subgroup Γ where
  carrier := {γ | ρ γ v = v}
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change ρ (a * b) v = v
    have ha' : ρ a v = v := ha
    have hb' : ρ b v = v := hb
    simp [map_mul, hb', ha']
  inv_mem' {a} ha := by
    change ρ a⁻¹ v = v
    have h := congrArg (ρ a⁻¹) ha
    simpa using h.symm

/-- Second integral singular homology $H_2(X; \mathbb{Z})$ of a topological space. -/
noncomputable abbrev H2Z (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℤ :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).obj (TopCat.of X)

/-- First rational singular homology $H_1(X; \mathbb{Q})$ of a topological space. -/
noncomputable abbrev H1Q (X : Type) [TopologicalSpace X] : ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

/-- A closed orientable topological surface of genus `g`, with orientability and genus tied to its
singular homology groups. -/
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

/-- The continuous map induced by a self-homeomorphism in `TopCat`. -/
def homeoToTopHom {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) :
    TopCat.of X ⟶ TopCat.of X :=
  TopCat.ofHom ⟨f, f.continuous⟩

/-- The induced automorphism on $H_2(X; \mathbb{Z})$. -/
noncomputable def mapH2 {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) :
    H2Z X ⟶ H2Z X :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℤ) 2).obj
    (ModuleCat.of ℤ ℤ)).map (homeoToTopHom f)

/-- The induced automorphism on $H_1(X; \mathbb{Q})$. -/
noncomputable def mapH1 {X : Type} [TopologicalSpace X] (f : X ≃ₜ X) :
    H1Q X ⟶ H1Q X :=
  ((AlgebraicTopology.singularHomologyFunctor.{0} (ModuleCat.{0} ℚ) 1).obj
    (ModuleCat.of ℚ ℚ)).map (homeoToTopHom f)

/-- The subgroup of orientation-preserving self-homeomorphisms of a closed orientable surface. -/
noncomputable def homeoPlus {g : ℕ} (S : ClosedOrientableSurface g) :
    Subgroup (S.carrier ≃ₜ S.carrier) where
  carrier := {f | (mapH2 f) = 𝟙 (H2Z S.carrier)}
  one_mem' := by
    change mapH2 (1 : S.carrier ≃ₜ S.carrier) = 𝟙 _
    unfold mapH2 homeoToTopHom
    have : TopCat.ofHom ⟨(1 : S.carrier ≃ₜ S.carrier),
        (1 : S.carrier ≃ₜ S.carrier).continuous⟩ = 𝟙 (TopCat.of S.carrier) := rfl
    rw [this, CategoryTheory.Functor.map_id]
  mul_mem' := by
    intro f h hf hh
    change (mapH2 (f * h)) = 𝟙 _
    have hcomp : homeoToTopHom (f * h) =
        CategoryTheory.CategoryStruct.comp (homeoToTopHom h) (homeoToTopHom f) := rfl
    unfold mapH2
    rw [hcomp, CategoryTheory.Functor.map_comp]
    change CategoryTheory.CategoryStruct.comp (mapH2 h) (mapH2 f) = 𝟙 _
    rw [hh, hf, CategoryTheory.Category.id_comp]
  inv_mem' := by
    intro f hf
    change (mapH2 f⁻¹) = 𝟙 _
    have hcomp : homeoToTopHom (f⁻¹ * f) =
        CategoryTheory.CategoryStruct.comp (homeoToTopHom f) (homeoToTopHom f⁻¹) := rfl
    have hid : (mapH2 (f⁻¹ * f)) = 𝟙 (H2Z S.carrier) := by
      rw [inv_mul_cancel]
      change mapH2 (1 : S.carrier ≃ₜ S.carrier) = 𝟙 _
      unfold mapH2 homeoToTopHom
      have : TopCat.ofHom ⟨(1 : S.carrier ≃ₜ S.carrier),
          (1 : S.carrier ≃ₜ S.carrier).continuous⟩ = 𝟙 (TopCat.of S.carrier) := rfl
      rw [this, CategoryTheory.Functor.map_id]
    have hmul : (mapH2 (f⁻¹ * f)) =
        CategoryTheory.CategoryStruct.comp (mapH2 f) (mapH2 f⁻¹) := by
      unfold mapH2
      rw [hcomp, CategoryTheory.Functor.map_comp]
    rw [hmul, hf, CategoryTheory.Category.id_comp] at hid
    exact hid

/-- A finite-degree unramified covering map between closed orientable surfaces. -/
structure FiniteSurfaceCover {g g' : ℕ}
    (S : ClosedOrientableSurface g) (S' : ClosedOrientableSurface g') where
  toFun : S'.carrier → S.carrier
  isCoveringMap : IsCoveringMap toFun
  degree : ℕ
  degree_pos : 0 < degree
  fiber_card : ∀ x, (toFun ⁻¹' {x}).ncard = degree

/-- The group of pairs $(f, \tilde{f}) \in \mathrm{Homeo}^+(\Sigma) \times \mathrm{Homeo}^+(\widetilde{\Sigma})$
such that $\tilde{f}$ is a lift of $f$ across the covering map $p$. -/
noncomputable def liftedHomeo {g g' : ℕ}
    {S : ClosedOrientableSurface g} {S' : ClosedOrientableSurface g'}
    (p : FiniteSurfaceCover S S') :
    Subgroup (homeoPlus S × homeoPlus S') where
  carrier := {q | ∀ y, p.toFun (q.2.1 y) = q.1.1 (p.toFun y)}
  one_mem' := fun _ => rfl
  mul_mem' := by
    intro a b ha hb y
    change p.toFun (a.2.1 (b.2.1 y)) =
      a.1.1 (b.1.1 (p.toFun y))
    rw [ha, hb]
  inv_mem' := by
    intro a ha y
    change p.toFun (a.2.1.symm y) = a.1.1.symm (p.toFun y)
    apply a.1.1.injective
    rw [Homeomorph.apply_symm_apply, ← ha, Homeomorph.apply_symm_apply]

/-- The higher Prym representation: the action of lifted orientation-preserving homeomorphisms on
$H_1(\widetilde{\Sigma}; \mathbb{Q})$. -/
noncomputable def higherPrymRep {g g' : ℕ}
    {S : ClosedOrientableSurface g} {S' : ClosedOrientableSurface g'}
    (p : FiniteSurfaceCover S S') :
    Representation ℚ (liftedHomeo p) (H1Q S'.carrier) where
  toFun q := (mapH1 q.1.2.1).hom
  map_one' := by
    ext x
    have hid : mapH1 (1 : S'.carrier ≃ₜ S'.carrier) = 𝟙 (H1Q S'.carrier) := by
      unfold mapH1 homeoToTopHom
      have : TopCat.ofHom ⟨(1 : S'.carrier ≃ₜ S'.carrier),
          (1 : S'.carrier ≃ₜ S'.carrier).continuous⟩ = 𝟙 (TopCat.of S'.carrier) := rfl
      rw [this, CategoryTheory.Functor.map_id]
    change ((mapH1 (1 : S'.carrier ≃ₜ S'.carrier)).hom) x = x
    rw [hid]
    rfl
  map_mul' a b := by
    ext x
    have hcomp : homeoToTopHom (a.1.2.1 * b.1.2.1) =
        CategoryTheory.CategoryStruct.comp (homeoToTopHom b.1.2.1) (homeoToTopHom a.1.2.1) := rfl
    have hmul : (mapH1 (a.1.2.1 * b.1.2.1)) =
        CategoryTheory.CategoryStruct.comp (mapH1 b.1.2.1) (mapH1 a.1.2.1) := by
      unfold mapH1
      rw [hcomp, CategoryTheory.Functor.map_comp]
    change ((mapH1 (a.1.2.1 * b.1.2.1)).hom) x = (mapH1 a.1.2.1).hom ((mapH1 b.1.2.1).hom x)
    rw [hmul]
    rfl

/-- The zero vector has finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_zero {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) : HasFiniteOrbit ρ 0 := by
  have : (Set.range fun γ : Γ => ρ γ (0 : V)) = {0} := by
    ext v
    constructor
    · rintro ⟨γ, rfl⟩; simp
    · intro hv; exact ⟨1, by simpa using hv.symm⟩
  simp [HasFiniteOrbit]

/-- The sum of two finite-orbit vectors has finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_add {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) {v w : V}
    (hv : HasFiniteOrbit ρ v) (hw : HasFiniteOrbit ρ w) :
    HasFiniteOrbit ρ (v + w) := by
  refine (hv.add hw).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨ρ γ v, ⟨γ, rfl⟩, ρ γ w, ⟨γ, rfl⟩, by simp⟩

/-- A rational multiple of a finite-orbit vector has finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_smul {Γ V : Type*} [Group Γ] [AddCommGroup V] [Module ℚ V]
    (ρ : Representation ℚ Γ V) (q : ℚ) {v : V} (hv : HasFiniteOrbit ρ v) :
    HasFiniteOrbit ρ (q • v) := by
  refine (hv.image fun x => q • x).subset ?_
  rintro _ ⟨γ, rfl⟩
  exact ⟨ρ γ v, ⟨γ, rfl⟩, by simp⟩

/-- A vector has finite orbit if and only if its stabilizer has finite index. -/
@[category test, AMS 14 20 57]
theorem hasFiniteOrbit_iff_stabilizer_finiteIndex {Γ V : Type*} [Group Γ]
    [AddCommGroup V] [Module ℚ V] (ρ : Representation ℚ Γ V) (v : V) :
    HasFiniteOrbit ρ v ↔ (orbitStabilizer ρ v).FiniteIndex := by
  let : MulAction Γ V :=
    { smul := fun γ x => ρ γ x
      one_smul := fun x => by change ρ 1 x = x; simp
      mul_smul := fun a b x => by change ρ (a * b) x = ρ a (ρ b x); simp [map_mul] }
  have hstab : MulAction.stabilizer Γ v = orbitStabilizer ρ v := by
    ext γ; rfl
  have horb : MulAction.orbit Γ v = Set.range (fun γ : Γ => ρ γ v) := rfl
  have e : MulAction.orbit Γ v ≃ Γ ⧸ orbitStabilizer ρ v := by
    rw [← hstab]
    exact MulAction.orbitEquivQuotientStabilizer Γ v
  constructor
  · intro hfin
    have : Finite (MulAction.orbit Γ v) := by rw [horb]; exact hfin.to_subtype
    have : Finite (Γ ⧸ orbitStabilizer ρ v) := Finite.of_equiv _ e
    exact Subgroup.finiteIndex_of_finite_quotient
  · intro hidx
    have : Finite (Γ ⧸ orbitStabilizer ρ v) := Subgroup.finite_quotient_of_finiteIndex
    have : Finite (MulAction.orbit Γ v) := Finite.of_equiv _ e.symm
    simpa [HasFiniteOrbit, ← horb] using Set.toFinite (MulAction.orbit Γ v)

/-- The trivial representation on a nontrivial space has a nonzero finite orbit. -/
@[category test, AMS 14 20 57]
theorem not_hasNoNonzeroFiniteOrbit_trivial {Γ V : Type*} [Group Γ] [AddCommGroup V]
    [Module ℚ V] [Nontrivial V] :
    ¬ HasNoNonzeroFiniteOrbit (Representation.trivial ℚ Γ V) := by
  intro h
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  apply hv
  apply h
  have : (Set.range fun _ : Γ => v) = {v} := by
    ext x
    simp [eq_comm]
  simp [HasFiniteOrbit, Representation.trivial_apply, this]

/-- Multiplication by powers of $2$ on $\mathbb{Q}$ has no nonzero finite orbit. -/
noncomputable def scalingRep : Representation ℚ (Multiplicative ℤ) ℚ where
  toFun k := ((2 : ℚ) ^ Multiplicative.toAdd k) • (LinearMap.id : ℚ →ₗ[ℚ] ℚ)
  map_one' := by
    ext
    simp
  map_mul' a b := by
    ext
    simp [zpow_add₀ (by norm_num : (2 : ℚ) ≠ 0), mul_comm]

/-- The scaling representation has no nonzero finite orbit. -/
@[category test, AMS 14 20 57]
theorem hasNoNonzeroFiniteOrbit_of_infinite_cyclic_scaling :
    HasNoNonzeroFiniteOrbit scalingRep := by
  intro v hv
  by_contra hne
  have hinj : Function.Injective fun k : ℤ => (2 : ℚ) ^ k * v := by
    intro a b hab
    have : (2 : ℚ) ^ a = (2 : ℚ) ^ b := mul_right_cancel₀ hne hab
    exact zpow_right_injective₀ (by norm_num) (by norm_num) this
  have hinf : (Set.range fun k : ℤ => (2 : ℚ) ^ k * v).Infinite :=
    Set.infinite_range_of_injective hinj
  have hsub : Set.range (fun k : ℤ => (2 : ℚ) ^ k * v) ⊆
      Set.range fun γ : Multiplicative ℤ => scalingRep γ v := by
    rintro _ ⟨k, rfl⟩
    exact ⟨Multiplicative.ofAdd k, by simp [scalingRep]⟩
  exact hinf (hv.subset hsub)

/--
**The Putman–Wieland conjecture for genus $g \ge 4$.**

For every finite unramified covering space $p : \widetilde{\Sigma} \to \Sigma_g$ of a closed
orientable surface of genus $g \ge 4$, no nonzero rational homology class in
$H_1(\widetilde{\Sigma}; \mathbb{Q})$ has a finite orbit under the higher Prym representation.
(The genus-$3$ case is excluded because Fu [Fu26, Theorem 1.1] constructs a degree-$81$
counterexample in genus $3$.)
-/
@[category research open, AMS 14 20 57]
theorem putman_wieland_conjecture (g g' : ℕ) (hg : 4 ≤ g)
    (S : ClosedOrientableSurface g) (S' : ClosedOrientableSurface g')
    (p : FiniteSurfaceCover S S') :
    HasNoNonzeroFiniteOrbit (higherPrymRep p) := by
  sorry

end PutmanWielandConjecture
