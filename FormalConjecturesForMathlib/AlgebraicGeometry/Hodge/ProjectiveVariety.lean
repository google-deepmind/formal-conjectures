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
/- Adapted from https://github.com/hodge-computer/statement (Apache-2.0). -/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Topology.KrullDimension
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations

/-!
# Smooth Projective Complex Varieties

This file defines complex projective space `CP N` with both its analytic (quotient) topology
and its projective Zariski topology `zariskiTopology N`, proves that Zariski-closed sets are
analytically closed, and defines `SmoothProjectiveVariety N d` together with its affine cone,
open cone lifts, Zariski Krull dimension, and Zariski-open complements.
-/

@[expose] public section

namespace AlgebraicGeometry.Hodge

open Set Topology TopologicalSpace

/-- Complex projective `N`-space `ℂℙ^N` equipped with its standard analytic quotient topology. -/
abbrev CP (N : ℕ) := Projectivization ℂ (Fin (N + 1) → ℂ)

/-- The analytic quotient topology on `CP N = ℙ ℂ (Fin (N + 1) → ℂ)`, coinduced by
`Projectivization.mk' ℂ`. -/
scoped instance instTopologicalSpaceCP (N : ℕ) : TopologicalSpace (CP N) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid ℂ (Fin (N + 1) → ℂ))))

private lemma isQuotientMap_mk'_cp (N : ℕ) :
    IsQuotientMap (Projectivization.mk' ℂ : {v : Fin (N + 1) → ℂ // v ≠ 0} → CP N) :=
  isQuotientMap_quotient_mk'

private lemma continuous_mk'_cp (N : ℕ) :
    Continuous (Projectivization.mk' ℂ : {v : Fin (N + 1) → ℂ // v ≠ 0} → CP N) :=
  continuous_quotient_mk'

/-- The projective common zero locus `V_+(S) ⊆ ℂℙ^N` of a set of multivariate polynomials. -/
def projZeroLocus {N : ℕ} (S : Set (MvPolynomial (Fin (N + 1)) ℂ)) : Set (CP N) :=
  {p | ∀ z : Fin (N + 1) → ℂ, (hz : z ≠ 0) → Projectivization.mk ℂ z hz = p →
    ∀ f ∈ S, MvPolynomial.eval z f = 0}

private lemma isHomogeneous_eval_smul {N m : ℕ} {f : MvPolynomial (Fin (N + 1)) ℂ}
    (hf : f.IsHomogeneous m) (c : ℂ) (z : Fin (N + 1) → ℂ) :
    MvPolynomial.eval (c • z) f = c ^ m * MvPolynomial.eval z f := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hdeg : ∑ i : Fin (N + 1), d i = m := by
    have h := hf (MvPolynomial.mem_support_iff.mp hd)
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using h
  simp only [Pi.smul_apply, smul_eq_mul, mul_pow, Finset.prod_mul_distrib,
    Finset.prod_pow_eq_pow_sum, hdeg]
  ring

lemma mem_projZeroLocus_mk_iff {N : ℕ} {S : Set (MvPolynomial (Fin (N + 1)) ℂ)}
    (hS : ∀ f ∈ S, ∃ m, f.IsHomogeneous m) {z : Fin (N + 1) → ℂ} (hz : z ≠ 0) :
    Projectivization.mk ℂ z hz ∈ projZeroLocus S ↔ ∀ f ∈ S, MvPolynomial.eval z f = 0 := by
  constructor
  · intro h
    exact h z hz rfl
  · intro h w hw hmk f hf
    obtain ⟨m, hm⟩ := hS f hf
    obtain ⟨c, hc⟩ := (Projectivization.mk_eq_mk_iff ℂ w z hw hz).mp hmk
    have hsmul : w = (c : ℂ) • z := hc.symm
    rw [hsmul, isHomogeneous_eval_smul hm (c : ℂ) z, h f hf, mul_zero]

/-- The family of Zariski-closed subsets of `ℂℙ^N`: projective zero loci of sets of homogeneous
polynomials. -/
def zariskiClosedSets (N : ℕ) : Set (Set (CP N)) :=
  {Z | ∃ S : Set (MvPolynomial (Fin (N + 1)) ℂ),
    (∀ f ∈ S, ∃ m, f.IsHomogeneous m) ∧ Z = projZeroLocus S}

lemma empty_mem_zariskiClosedSets (N : ℕ) : ∅ ∈ zariskiClosedSets N := by
  refine ⟨{(1 : MvPolynomial (Fin (N + 1)) ℂ)}, ?_, ?_⟩
  · intro f hf
    rw [mem_singleton_iff.mp hf]
    exact ⟨0, MvPolynomial.isHomogeneous_one _ _⟩
  · ext p
    simp only [mem_empty_iff_false, false_iff]
    intro hp
    have h1 := hp p.rep p.rep_nonzero p.mk_rep 1 (mem_singleton 1)
    simp at h1

lemma univ_mem_zariskiClosedSets (N : ℕ) : Set.univ ∈ zariskiClosedSets N := by
  refine ⟨∅, by simp, ?_⟩
  ext p
  simp [projZeroLocus]

lemma sInter_mem_zariskiClosedSets (N : ℕ) (A : Set (Set (CP N)))
    (hA : A ⊆ zariskiClosedSets N) : ⋂₀ A ∈ zariskiClosedSets N := by
  classical
  let S : ∀ Z : A, Set (MvPolynomial (Fin (N + 1)) ℂ) := fun Z => (hA Z.2).choose
  have hS_hom : ∀ Z : A, ∀ f ∈ S Z, ∃ m, f.IsHomogeneous m := fun Z => (hA Z.2).choose_spec.1
  have hS_eq : ∀ Z : A, (Z : Set (CP N)) = projZeroLocus (S Z) := fun Z => (hA Z.2).choose_spec.2
  refine ⟨⋃ Z : A, S Z, ?_, ?_⟩
  · rintro f hf
    obtain ⟨Z, hZ⟩ := mem_iUnion.mp hf
    exact hS_hom Z f hZ
  · ext p
    simp only [mem_sInter]
    constructor
    · intro hp z hz hmk f hf
      obtain ⟨Z, hZ⟩ := mem_iUnion.mp hf
      have hpZ : p ∈ (Z : Set (CP N)) := hp Z Z.2
      rw [hS_eq Z] at hpZ
      exact hpZ z hz hmk f hZ
    · intro hp Z hZ
      have hZeq : Z = projZeroLocus (S ⟨Z, hZ⟩) := hS_eq ⟨Z, hZ⟩
      rw [hZeq]
      intro z hz hmk f hf
      exact hp z hz hmk f (mem_iUnion.mpr ⟨⟨Z, hZ⟩, hf⟩)

lemma union_mem_zariskiClosedSets (N : ℕ) {Z₁ Z₂ : Set (CP N)}
    (h₁ : Z₁ ∈ zariskiClosedSets N) (h₂ : Z₂ ∈ zariskiClosedSets N) :
    Z₁ ∪ Z₂ ∈ zariskiClosedSets N := by
  obtain ⟨S₁, hS₁_hom, rfl⟩ := h₁
  obtain ⟨S₂, hS₂_hom, rfl⟩ := h₂
  let S : Set (MvPolynomial (Fin (N + 1)) ℂ) :=
    {h | ∃ f ∈ S₁, ∃ g ∈ S₂, h = f * g}
  have hS_hom : ∀ h ∈ S, ∃ m, h.IsHomogeneous m := by
    rintro h ⟨f, hf, g, hg, rfl⟩
    obtain ⟨m₁, hm₁⟩ := hS₁_hom f hf
    obtain ⟨m₂, hm₂⟩ := hS₂_hom g hg
    exact ⟨m₁ + m₂, hm₁.mul hm₂⟩
  refine ⟨S, hS_hom, ?_⟩
  ext p
  induction p using Projectivization.ind with
  | h z hz =>
    rw [mem_union, mem_projZeroLocus_mk_iff hS₁_hom hz, mem_projZeroLocus_mk_iff hS₂_hom hz,
      mem_projZeroLocus_mk_iff hS_hom hz]
    constructor
    · rintro (h | h) _ ⟨f, hf, g, hg, rfl⟩
      · simp [h f hf]
      · simp [h g hg]
    · intro h
      by_cases h1 : ∀ f ∈ S₁, MvPolynomial.eval z f = 0
      · exact Or.inl h1
      · right
        push Not at h1
        obtain ⟨f, hf, hfz⟩ := h1
        intro g hg
        have hfg : MvPolynomial.eval z (f * g) = 0 := h (f * g) ⟨f, hf, g, hg, rfl⟩
        rw [map_mul, mul_eq_zero] at hfg
        exact hfg.resolve_left hfz

/-- The projective Zariski topology on `ℂℙ^N`. -/
@[instance_reducible]
def zariskiTopology (N : ℕ) : TopologicalSpace (CP N) :=
  TopologicalSpace.ofClosed (zariskiClosedSets N)
    (empty_mem_zariskiClosedSets N)
    (sInter_mem_zariskiClosedSets N)
    (fun _ h₁ _ h₂ => union_mem_zariskiClosedSets N h₁ h₂)

lemma isClosed_zariskiTopology_iff {N : ℕ} {Z : Set (CP N)} :
    IsClosed[zariskiTopology N] Z ↔ Z ∈ zariskiClosedSets N := by
  let _ : TopologicalSpace (CP N) := zariskiTopology N
  rw [← isOpen_compl_iff]
  change Zᶜᶜ ∈ zariskiClosedSets N ↔ Z ∈ zariskiClosedSets N
  rw [compl_compl]

/-- Every Zariski-closed subset of `ℂℙ^N` is closed in the analytic topology. -/
theorem isClosed_analytic_of_isClosed_zariski {N : ℕ} {Z : Set (CP N)}
    (hZ : IsClosed[zariskiTopology N] Z) : IsClosed Z := by
  rw [isClosed_zariskiTopology_iff] at hZ
  obtain ⟨S, hS_hom, rfl⟩ := hZ
  rw [← (isQuotientMap_mk'_cp N).isClosed_preimage]
  have hpre : Projectivization.mk' ℂ ⁻¹' projZeroLocus S =
      ⋂ f ∈ S, {z : {v : Fin (N + 1) → ℂ // v ≠ 0} | MvPolynomial.eval z.1 f = 0} := by
    ext z
    simp only [mem_preimage, Projectivization.mk'_eq_mk, mem_projZeroLocus_mk_iff hS_hom z.2,
      mem_iInter, mem_ofPred_eq]
  rw [hpre]
  refine isClosed_biInter fun f _ => ?_
  have hcont : Continuous (fun z : {v : Fin (N + 1) → ℂ // v ≠ 0} => MvPolynomial.eval z.1 f) :=
    (MvPolynomial.continuous_eval (p := f)).comp continuous_subtype_val
  exact isClosed_singleton.preimage hcont

/- ### Calculus helpers for multivariate polynomials -/

lemma mvPolynomial_contDiff_eval {N : ℕ} (F : MvPolynomial (Fin (N + 1)) ℂ) :
    ContDiff ℂ (⊤ : WithTop ℕ∞) (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v F) := by
  induction F using MvPolynomial.induction_on with
  | C a =>
    simpa using contDiff_const
  | add p q hp hq =>
    simpa [map_add] using hp.add hq
  | mul_X p i hp =>
    have hcoord : ContDiff ℂ (⊤ : WithTop ℕ∞) (fun v : Fin (N + 1) → ℂ => v i) :=
      (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i).contDiff
    simpa [map_mul, MvPolynomial.eval_X] using hp.mul hcoord

lemma mvPolynomial_differentiable_eval {N : ℕ} (F : MvPolynomial (Fin (N + 1)) ℂ) :
    Differentiable ℂ (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v F) :=
  (mvPolynomial_contDiff_eval F).differentiable (by simp)

/-- Scaling of the Fréchet derivative of a homogeneous polynomial. -/
lemma fderiv_mvPolynomial_eval_smul {N m : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous m) (c : ℂ) (z v : Fin (N + 1) → ℂ) :
    fderiv ℂ (fun w => MvPolynomial.eval w F) (c • z) (c • v) =
      c ^ m * fderiv ℂ (fun w => MvPolynomial.eval w F) z v := by
  let g : (Fin (N + 1) → ℂ) → ℂ := fun w => MvPolynomial.eval w F
  have hg : Differentiable ℂ g := mvPolynomial_differentiable_eval F
  let L : (Fin (N + 1) → ℂ) →L[ℂ] (Fin (N + 1) → ℂ) := c • ContinuousLinearMap.id ℂ _
  have hcomp : (fun w => g (L w)) = fun w => c ^ m * g w := by
    ext w
    exact isHomogeneous_eval_smul hF c w
  have h1 : HasFDerivAt (fun w => g (L w)) ((fderiv ℂ g (L z)).comp L) z :=
    (hg (L z)).hasFDerivAt.comp z L.hasFDerivAt
  have h2 : HasFDerivAt (fun w => c ^ m * g w) (c ^ m • fderiv ℂ g z) z :=
    (hg z).hasFDerivAt.const_smul (c ^ m)
  rw [hcomp] at h1
  have heq := h1.unique h2
  have happ := congrArg (fun T : (Fin (N + 1) → ℂ) →L[ℂ] ℂ => T v) heq
  simpa [L, g, smul_eq_mul] using happ

/-- Euler's homogeneous function theorem for homogeneous multivariate polynomials over `ℂ`. -/
lemma fderiv_mvPolynomial_eval_self {N m : ℕ} {F : MvPolynomial (Fin (N + 1)) ℂ}
    (hF : F.IsHomogeneous m) (z : Fin (N + 1) → ℂ) :
    fderiv ℂ (fun w => MvPolynomial.eval w F) z z = (m : ℂ) * MvPolynomial.eval z F := by
  let g : (Fin (N + 1) → ℂ) → ℂ := fun w => MvPolynomial.eval w F
  have hg : Differentiable ℂ g := mvPolynomial_differentiable_eval F
  let γ : ℂ → Fin (N + 1) → ℂ := fun t => t • z
  have hγ : HasDerivAt γ z 1 := by
    simpa using (hasDerivAt_id (1 : ℂ)).smul_const z
  have h1 : HasDerivAt (fun t => g (γ t)) (fderiv ℂ g (γ 1) z) 1 :=
    (hg (γ 1)).hasFDerivAt.comp_hasDerivAt 1 hγ
  have hcomp : (fun t => g (γ t)) = fun t => t ^ m * g z := by
    ext t
    exact isHomogeneous_eval_smul hF t z
  have h2 : HasDerivAt (fun t : ℂ => t ^ m * g z) ((m : ℂ) * (1 : ℂ) ^ (m - 1) * g z) 1 :=
    (hasDerivAt_pow m (1 : ℂ)).mul_const (g z)
  rw [hcomp] at h1
  have heq := h1.unique h2
  simpa [γ, g] using heq

/- ### Smooth projective varieties -/

/-- A smooth projective complex variety of complex dimension `d` in `ℂℙ^N`. -/
structure SmoothProjectiveVariety (N d : ℕ) where
  dim_le : d ≤ N
  carrier : Set (CP N)
  isClosed_zariski : IsClosed[zariskiTopology N] carrier
  isSmooth : ∀ z : Fin (N + 1) → ℂ, (hz : z ≠ 0) → Projectivization.mk ℂ z hz ∈ carrier →
    ∃ (W : Set (Fin (N + 1) → ℂ)) (F : Fin (N - d) → MvPolynomial (Fin (N + 1)) ℂ),
      IsOpen W ∧ z ∈ W ∧ (∀ w ∈ W, w ≠ 0) ∧
      (∀ j, ∃ m, (F j).IsHomogeneous m) ∧
      (∀ j, ∀ w : Fin (N + 1) → ℂ, (hw : w ≠ 0) →
        Projectivization.mk ℂ w hw ∈ carrier → MvPolynomial.eval w (F j) = 0) ∧
      (∀ w ∈ W, (∃ hw : w ≠ 0, Projectivization.mk ℂ w hw ∈ carrier) ↔
        ∀ j, MvPolynomial.eval w (F j) = 0) ∧
      LinearIndependent ℂ (fun j => fderiv ℂ (fun v => MvPolynomial.eval v (F j)) z)

/-- The Zariski Krull dimension of any subset `Z ⊆ ℂℙ^N`. -/
noncomputable def zariskiDim {N : ℕ} (Z : Set (CP N)) : WithBot ℕ∞ :=
  @topologicalKrullDim ↥Z (TopologicalSpace.induced Subtype.val (zariskiTopology N))

namespace SmoothProjectiveVariety

variable {N d : ℕ} (X : SmoothProjectiveVariety N d)

/-- `X` as a topological space in `TopCat.{0}` with the analytic subspace topology. -/
noncomputable abbrev topCat : TopCat.{0} := TopCat.of ↥X.carrier

/-- The carrier of `X` is closed in the analytic topology on `ℂℙ^N`. -/
theorem isClosed_analytic : IsClosed X.carrier :=
  isClosed_analytic_of_isClosed_zariski X.isClosed_zariski

/-- The punctured affine cone `X̂ ⊂ ℂ^{N+1} \ {0}` over `X`. -/
def cone : Set (Fin (N + 1) → ℂ) :=
  {z | ∃ hz : z ≠ 0, Projectivization.mk ℂ z hz ∈ X.carrier}

/-- The preimage in the affine cone `X̂` of an analytic open subset `U ⊆ X`. -/
def coneOfOpen (U : Opens X.topCat) : Set (Fin (N + 1) → ℂ) :=
  {z | ∃ hz : z ≠ 0, ∃ hx : Projectivization.mk ℂ z hz ∈ X.carrier,
    ⟨Projectivization.mk ℂ z hz, hx⟩ ∈ U}

/-- The analytic open complement `X \ Z` of a Zariski-closed set `Z ⊆ ℂℙ^N`. -/
def complOpen (Z : Set (CP N)) (hZ : IsClosed[zariskiTopology N] Z) : Opens X.topCat :=
  ⟨{x : X.topCat | (x : CP N) ∉ Z},
    (isClosed_analytic_of_isClosed_zariski hZ).isOpen_compl.preimage continuous_subtype_val⟩

lemma coneOfOpen_subset_cone (U : Opens X.topCat) : X.coneOfOpen U ⊆ X.cone :=
  fun _ ⟨hz, hx, _⟩ => ⟨hz, hx⟩

lemma coneOfOpen_mono {U V : Opens X.topCat} (h : U ≤ V) : X.coneOfOpen U ⊆ X.coneOfOpen V :=
  fun _ ⟨hz, hx, hU⟩ => ⟨hz, hx, h hU⟩

lemma ne_zero_of_mem_cone {z : Fin (N + 1) → ℂ} (hz : z ∈ X.cone) : z ≠ 0 := hz.1

lemma ne_zero_of_mem_coneOfOpen {U : Opens X.topCat} {z : Fin (N + 1) → ℂ}
    (hz : z ∈ X.coneOfOpen U) : z ≠ 0 := hz.1

lemma smul_mem_cone {c : ℂ} (hc : c ≠ 0) {z : Fin (N + 1) → ℂ} (hz : z ∈ X.cone) :
    c • z ∈ X.cone := by
  obtain ⟨hz0, hx⟩ := hz
  have hcz : c • z ≠ 0 := smul_ne_zero hc hz0
  refine ⟨hcz, ?_⟩
  have hmk : Projectivization.mk ℂ (c • z) hcz = Projectivization.mk ℂ z hz0 :=
    (Projectivization.mk_eq_mk_iff ℂ (c • z) z hcz hz0).mpr ⟨Units.mk0 c hc, rfl⟩
  rwa [hmk]

lemma smul_mem_coneOfOpen {U : Opens X.topCat} {c : ℂ} (hc : c ≠ 0) {z : Fin (N + 1) → ℂ}
    (hz : z ∈ X.coneOfOpen U) : c • z ∈ X.coneOfOpen U := by
  obtain ⟨hz0, hx, hU⟩ := hz
  have hcz : c • z ≠ 0 := smul_ne_zero hc hz0
  have hmk : Projectivization.mk ℂ (c • z) hcz = Projectivization.mk ℂ z hz0 :=
    (Projectivization.mk_eq_mk_iff ℂ (c • z) z hcz hz0).mpr ⟨Units.mk0 c hc, rfl⟩
  refine ⟨hcz, hmk ▸ hx, ?_⟩
  convert hU using 1
  exact Subtype.ext hmk

lemma coneOfOpen_iSup {ι : Type*} (U : ι → Opens X.topCat) :
    X.coneOfOpen (iSup U) = ⋃ i, X.coneOfOpen (U i) := by
  ext z
  simp only [coneOfOpen, mem_ofPred_eq, mem_iUnion]
  constructor
  · rintro ⟨hz, hx, hU⟩
    rw [Opens.mem_iSup] at hU
    obtain ⟨i, hi⟩ := hU
    exact ⟨i, hz, hx, hi⟩
  · rintro ⟨i, hz, hx, hi⟩
    exact ⟨hz, hx, Opens.mem_iSup.mpr ⟨i, hi⟩⟩

lemma exists_open_nhds_coneOfOpen (U : Opens X.topCat) {z : Fin (N + 1) → ℂ}
    (hz : z ∈ X.coneOfOpen U) :
    ∃ W : Set (Fin (N + 1) → ℂ), IsOpen W ∧ z ∈ W ∧ (∀ w ∈ W, w ≠ 0) ∧
      (∀ w ∈ W, w ∈ X.cone → w ∈ X.coneOfOpen U) := by
  obtain ⟨hz0, hx, hU⟩ := hz
  obtain ⟨V, hVopen, hVeq⟩ := isOpen_induced_iff.mp U.isOpen
  let W : Set (Fin (N + 1) → ℂ) :=
    {w | ∃ hw : w ≠ 0, Projectivization.mk ℂ w hw ∈ V}
  have hWopen : IsOpen W := by
    have hpre : IsOpen (Projectivization.mk' ℂ ⁻¹' V) :=
      hVopen.preimage (continuous_mk'_cp N)
    have hopenSub : IsOpen ({w : Fin (N + 1) → ℂ | w ≠ 0}) := isOpen_ne
    have hW_eq : W = Subtype.val '' (Projectivization.mk' ℂ ⁻¹' V) := by
      ext w
      constructor
      · rintro ⟨hw, hwV⟩
        exact ⟨⟨w, hw⟩, hwV, rfl⟩
      · rintro ⟨⟨w, hw⟩, hwV, rfl⟩
        exact ⟨hw, hwV⟩
    rw [hW_eq]
    exact hopenSub.isOpenMap_subtype_val _ hpre
  refine ⟨W, hWopen, ?_, ?_, ?_⟩
  · refine ⟨hz0, ?_⟩
    have : (⟨Projectivization.mk ℂ z hz0, hx⟩ : X.carrier) ∈ Subtype.val ⁻¹' V := by
      rw [hVeq]; exact hU
    exact this
  · intro w hw; exact hw.1
  · rintro w ⟨hw0, hwV⟩ ⟨_, hwx⟩
    refine ⟨hw0, hwx, ?_⟩
    have : (⟨Projectivization.mk ℂ w hw0, hwx⟩ : X.carrier) ∈ Subtype.val ⁻¹' V := hwV
    rwa [hVeq] at this

/- ### Concrete Examples -/

/-- Complex projective space `ℂℙ^N` as a smooth projective variety of dimension `N` in `ℂℙ^N`. -/
def projectiveSpace (N : ℕ) : SmoothProjectiveVariety N N where
  dim_le := le_refl N
  carrier := Set.univ
  isClosed_zariski := isClosed_zariskiTopology_iff.mpr (univ_mem_zariskiClosedSets N)
  isSmooth z hz _ := by
    refine ⟨{w | w ≠ 0}, fun j => Fin.elim0 (Nat.sub_self N ▸ j), isOpen_ne, hz, fun _ hw => hw,
      ?_, ?_, ?_, ?_⟩
    · intro j; exact Fin.elim0 (Nat.sub_self N ▸ j)
    · intro j; exact Fin.elim0 (Nat.sub_self N ▸ j)
    · intro w hw
      refine ⟨fun _ j => Fin.elim0 (Nat.sub_self N ▸ j), fun _ => ⟨hw, trivial⟩⟩
    · have : IsEmpty (Fin (N - N)) := by rw [Nat.sub_self]; infer_instance
      exact linearIndependent_empty_type

/-- A smooth projective hypersurface `V_+(F) ⊆ ℂℙ^N` of dimension `N - 1` defined by a
homogeneous polynomial `F` whose gradient does not vanish on `V_+(F)`. -/
def hypersurface {N : ℕ} (hN : 1 ≤ N) (F : MvPolynomial (Fin (N + 1)) ℂ) {m : ℕ}
    (hF : F.IsHomogeneous m)
    (hreg : ∀ z : Fin (N + 1) → ℂ, z ≠ 0 → MvPolynomial.eval z F = 0 →
      fderiv ℂ (fun v => MvPolynomial.eval v F) z ≠ 0) :
    SmoothProjectiveVariety N (N - 1) where
  dim_le := Nat.sub_le N 1
  carrier := projZeroLocus {F}
  isClosed_zariski := by
    rw [isClosed_zariskiTopology_iff]
    exact ⟨{F}, fun f hf => by rw [mem_singleton_iff.mp hf]; exact ⟨m, hF⟩, rfl⟩
  isSmooth z hz hmem := by
    have hS : ∀ f ∈ ({F} : Set (MvPolynomial (Fin (N + 1)) ℂ)), ∃ k, f.IsHomogeneous k :=
      fun f hf => by rw [mem_singleton_iff.mp hf]; exact ⟨m, hF⟩
    have hsub : N - (N - 1) = 1 := by omega
    refine ⟨{w | w ≠ 0}, fun _ => F, isOpen_ne, hz, fun _ hw => hw, ?_, ?_, ?_, ?_⟩
    · intro _; exact ⟨m, hF⟩
    · intro _ w hw hwm
      exact (mem_projZeroLocus_mk_iff hS hw).mp hwm F (mem_singleton F)
    · intro w hw
      constructor
      · rintro ⟨hw', hwm⟩ _
        exact (mem_projZeroLocus_mk_iff hS hw').mp hwm F (mem_singleton F)
      · intro heval
        refine ⟨hw, (mem_projZeroLocus_mk_iff hS hw).mpr fun f hf => ?_⟩
        rw [mem_singleton_iff.mp hf]
        exact heval ⟨0, by omega⟩
    · have hFz : MvPolynomial.eval z F = 0 :=
        (mem_projZeroLocus_mk_iff hS hz).mp hmem F (mem_singleton F)
      have hne : fderiv ℂ (fun v => MvPolynomial.eval v F) z ≠ 0 := hreg z hz hFz
      rw [Fintype.linearIndependent_iff]
      intro g hg i
      have hfin : (Finset.univ : Finset (Fin (N - (N - 1)))) = {i} := by
        ext j
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Fin.ext (by omega)
      rw [hfin, Finset.sum_singleton, smul_eq_zero] at hg
      exact hg.resolve_right hne

end SmoothProjectiveVariety

/- ### Concrete Smooth Projective Varieties -/

/-- The single point `ℂℙ^0` as a smooth `0`-dimensional projective variety. -/
def pointVariety : SmoothProjectiveVariety 0 0 :=
  SmoothProjectiveVariety.projectiveSpace 0

/-- The Zariski dimension of `ℂℙ^0` is `0`. -/
theorem zariskiDim_cp0 : zariskiDim (Set.univ : Set (CP 0)) = 0 := by
  unfold zariskiDim
  let t : TopologicalSpace (Set.univ : Set (CP 0)) :=
    TopologicalSpace.induced Subtype.val (zariskiTopology 0)
  have hsub : Subsingleton (CP 0) := by
    constructor
    intro x y
    induction x using Projectivization.ind with
    | h u hu =>
      induction y using Projectivization.ind with
      | h v hv =>
        have hu0 : u 0 ≠ 0 := by
          intro h
          apply hu
          ext i
          fin_cases i
          exact h
        have hv0 : v 0 ≠ 0 := by
          intro h
          apply hv
          ext i
          fin_cases i
          exact h
        rw [Projectivization.mk_eq_mk_iff]
        refine ⟨Units.mk0 (u 0 / v 0) (div_ne_zero hu0 hv0), ?_⟩
        ext i
        fin_cases i
        change (u 0 / v 0) * v 0 = u 0
        exact div_mul_cancel₀ (u 0) hv0
  have hsubU : Subsingleton (Set.univ : Set (CP 0)) := inferInstance
  have hneU : Nonempty (Set.univ : Set (CP 0)) :=
    ⟨⟨Projectivization.mk ℂ (fun _ => 1) (fun h => one_ne_zero (congrFun h 0)), Set.mem_univ _⟩⟩
  have hdisc : @DiscreteTopology (Set.univ : Set (CP 0)) t :=
    @Subsingleton.discreteTopology _ t hsubU
  have hle : @topologicalKrullDim (Set.univ : Set (CP 0)) t ≤ 0 :=
    @topologicalKrullDim_zero_of_discreteTopology _ t hdisc
  have hge : 0 ≤ @topologicalKrullDim (Set.univ : Set (CP 0)) t := by
    unfold topologicalKrullDim Order.krullDim
    let ic : @IrreducibleCloseds (Set.univ : Set (CP 0)) t :=
      ⟨Set.univ,
        ⟨Set.univ_nonempty, fun u v _ _ h1 h2 => by
          obtain ⟨x, _, hxu⟩ := h1
          obtain ⟨y, _, hyv⟩ := h2
          rw [hsubU.elim y x] at hyv
          exact ⟨x, Set.mem_univ x, hxu, hyv⟩⟩,
        @isClosed_univ _ t⟩
    exact le_iSup (fun s : LTSeries (@IrreducibleCloseds (Set.univ : Set (CP 0)) t) =>
      (s.length : WithBot ℕ∞)) (RelSeries.singleton _ ic)
  exact le_antisymm hle hge

/-- The Fermat homogeneous polynomial `∑_{i=0}^N X_i^m` in `ℂ[X_0, …, X_N]`. -/
noncomputable def fermatPoly (N m : ℕ) : MvPolynomial (Fin (N + 1)) ℂ :=
  ∑ i : Fin (N + 1), (MvPolynomial.X i) ^ m

lemma fermatPoly_isHomogeneous (N m : ℕ) : (fermatPoly N m).IsHomogeneous m := by
  refine MvPolynomial.IsHomogeneous.sum _ _ _ fun i _ => ?_
  simpa using (MvPolynomial.isHomogeneous_X ℂ i).pow m

/-- Every Fermat hypersurface `V_+(∑ X_i^m) ⊆ ℂℙ^N` (`N ≥ 1`, `m ≥ 1`) is a smooth projective
variety of dimension `N - 1`. -/
noncomputable def fermatHypersurface {N m : ℕ} (hN : 1 ≤ N) (hm : 1 ≤ m) :
    SmoothProjectiveVariety N (N - 1) :=
  SmoothProjectiveVariety.hypersurface hN (fermatPoly N m) (fermatPoly_isHomogeneous N m)
    fun z hz _ => by
      have hex : ∃ i : Fin (N + 1), z i ≠ 0 := by
        by_contra h
        push Not at h
        exact hz (funext h)
      obtain ⟨i₀, hi₀⟩ := hex
      let proj : Fin (N + 1) → ((Fin (N + 1) → ℂ) →L[ℂ] ℂ) :=
        fun i => ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin (N + 1) => ℂ) i
      have hderiv :
          HasFDerivAt (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v (fermatPoly N m))
            (∑ i : Fin (N + 1), ((m : ℂ) * (z i) ^ (m - 1)) • proj i) z := by
        have hfun :
            (fun v : Fin (N + 1) → ℂ => MvPolynomial.eval v (fermatPoly N m)) =
              fun v => ∑ i : Fin (N + 1), (v i) ^ m := by
          ext v
          simp [fermatPoly]
        rw [hfun]
        have hterm : ∀ i : Fin (N + 1),
            HasFDerivAt (fun v : Fin (N + 1) → ℂ => (v i) ^ m)
              (((m : ℂ) * (z i) ^ (m - 1)) • proj i) z := by
          intro i
          have hp : HasFDerivAt (fun v : Fin (N + 1) → ℂ => v i) (proj i) z :=
            (proj i).hasFDerivAt
          simpa [smul_eq_mul] using hp.pow m
        simpa using HasFDerivAt.fun_sum (u := Finset.univ) fun i _ => hterm i
      rw [hderiv.fderiv]
      intro hzero
      have heval := congrArg (fun L => L (Pi.single i₀ (1 : ℂ))) hzero
      simp only [FunLike.coe_sum, Finset.sum_apply, FunLike.coe_smul, Pi.smul_apply, proj,
        ContinuousLinearMap.proj_apply, smul_eq_mul] at heval
      change (∑ i : Fin (N + 1),
          (m : ℂ) * z i ^ (m - 1) * (Pi.single i₀ (1 : ℂ) : Fin (N + 1) → ℂ) i) = 0 at heval
      have hsum :
          (∑ i : Fin (N + 1),
              (m : ℂ) * z i ^ (m - 1) * (Pi.single i₀ (1 : ℂ) : Fin (N + 1) → ℂ) i) =
            (m : ℂ) * z i₀ ^ (m - 1) := by
        rw [Finset.sum_eq_single i₀]
        · simp
        · intro i _ hne
          simp [Pi.single_eq_of_ne hne]
        · intro hmem
          exact (hmem (Finset.mem_univ i₀)).elim
      rw [hsum] at heval
      have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hzpow : z i₀ ^ (m - 1) ≠ 0 := pow_ne_zero (m - 1) hi₀
      exact mul_ne_zero hm0 hzpow heval

/-- The Fermat sextic fourfold `∑_{i=0}^5 X_i^6 = 0` in `ℂℙ^5` as a `SmoothProjectiveVariety 5 4`. -/
noncomputable def fermatSexticFourfold : SmoothProjectiveVariety 5 4 :=
  fermatHypersurface (N := 5) (m := 6) (by omega) (by omega)

end AlgebraicGeometry.Hodge
