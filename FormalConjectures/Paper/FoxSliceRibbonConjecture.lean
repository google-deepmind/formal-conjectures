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
# Fox's slice-ribbon conjecture

Fox asked whether every smoothly slice knot in $S^3$ is a ribbon knot. A knot is smoothly slice
when it bounds a smooth properly embedded disk in the $4$-ball. It is ribbon when it bounds such a
disk on which the squared radial function is Morse and has no interior local maximum. Every ribbon
knot is smoothly slice. The converse is open.

*References:*
* R. H. Fox, *Some problems in knot theory*, Topology of 3-manifolds and related topics,
  Prentice-Hall (1962), 168–176, Problem 25.
* C. McA. Gordon, *Ribbon concordance of knots in the $3$-sphere*, Math. Ann. **257** (1981),
  157–170.
* R. E. Gompf and A. I. Stipsicz, *4-Manifolds and Kirby Calculus*, Graduate Studies in
  Mathematics **20**, American Mathematical Society (1999).
-/

@[expose] public section

open Filter Metric
open scoped ContDiff RealInnerProductSpace Topology

namespace FoxSliceRibbonConjecture

/-- The Euclidean plane. -/
abbrev R2 := EuclideanSpace ℝ (Fin 2)

/-- Euclidean $4$-space. -/
abbrev R4 := EuclideanSpace ℝ (Fin 4)

/-- The unit circle in the plane. -/
def OnCircle (u : R2) : Prop :=
  ‖u‖ = 1

/-- The closed unit disk in the plane. -/
def InDisk (u : R2) : Prop :=
  ‖u‖ ≤ 1

/-- The open unit disk in the plane. -/
def InOpenDisk (u : R2) : Prop :=
  ‖u‖ < 1

/-- A smooth knot in $S^3$, given by a smooth map that embeds the unit circle. -/
structure SmoothKnot where
  /-- A smooth extension of the knot to the plane. -/
  toFun : R2 → R4
  smooth : ContDiff ℝ ∞ toFun
  maps_sphere : ∀ u, OnCircle u → ‖toFun u‖ = 1
  inj : ∀ u v, OnCircle u → OnCircle v → toFun u = toFun v → u = v
  immersion : ∀ u, OnCircle u → Function.Injective (fderiv ℝ toFun u)

/-- A smooth slice disk in $B^4$ bounded by the knot `K`. -/
structure SliceDisk (K : SmoothKnot) where
  /-- A smooth extension of the slice disk to the plane. -/
  toFun : R2 → R4
  smooth : ContDiff ℝ ∞ toFun
  injective : ∀ u v, InDisk u → InDisk v → toFun u = toFun v → u = v
  immersion : ∀ u, InDisk u → Function.Injective (fderiv ℝ toFun u)
  maps_ball : ∀ u, InDisk u → ‖toFun u‖ ≤ 1
  proper : ∀ u, InDisk u → (‖toFun u‖ = 1 ↔ OnCircle u)
  boundary : ∀ u, OnCircle u → toFun u = K.toFun u
  transverse : ∀ u, OnCircle u → ⟪toFun u, fderiv ℝ toFun u u⟫ ≠ 0

/-- A knot is smoothly slice when it bounds a smooth slice disk in $B^4$. -/
def IsSmoothlySlice (K : SmoothKnot) : Prop :=
  Nonempty (SliceDisk K)

/-- The squared radial function of a map into $\mathbb{R}^4$. -/
noncomputable def radialSq (f : R2 → R4) (u : R2) : ℝ :=
  ‖f u‖ ^ 2

/-- The Hessian of a real function on the plane, as a continuous bilinear form. -/
noncomputable def hessian (r : R2 → ℝ) (u : R2) : R2 →L[ℝ] R2 →L[ℝ] ℝ :=
  fderiv ℝ (fun x => fderiv ℝ r x) u

/-- The Hessian is nondegenerate when its left kernel is trivial. -/
def HessianNondegenerate (r : R2 → ℝ) (u : R2) : Prop :=
  ∀ v, (∀ w, hessian r u v w = 0) → v = 0

/-- A slice disk is ribbon when the squared radial function is Morse on the open disk and has no
interior local maximum. -/
def IsRibbonDisk {K : SmoothKnot} (D : SliceDisk K) : Prop :=
  ∀ u, InOpenDisk u → fderiv ℝ (radialSq D.toFun) u = 0 →
    HessianNondegenerate (radialSq D.toFun) u ∧ ¬ IsLocalMax (radialSq D.toFun) u

/-- A knot is ribbon when it bounds a ribbon slice disk. -/
def IsRibbon (K : SmoothKnot) : Prop :=
  ∃ D : SliceDisk K, IsRibbonDisk D

/--
**Fox's slice-ribbon conjecture.**

Every smoothly slice knot in $S^3$ is ribbon.
-/
@[category research open, AMS 57]
theorem fox_slice_ribbon_conjecture (K : SmoothKnot) (hK : IsSmoothlySlice K) : IsRibbon K := by
  sorry

/-- Every ribbon knot is smoothly slice. -/
@[category test, AMS 57]
theorem IsRibbon.isSmoothlySlice {K : SmoothKnot} (hK : IsRibbon K) : IsSmoothlySlice K := by
  obtain ⟨D, _⟩ := hK
  exact ⟨D⟩

/-- The interior of a slice disk lies in the open $4$-ball. -/
@[category test, AMS 57]
theorem sliceDisk_interior_lt_one {K : SmoothKnot} (D : SliceDisk K) {u : R2}
    (hu : InOpenDisk u) : ‖D.toFun u‖ < 1 := by
  have hdisk : InDisk u := le_of_lt hu
  have hle : ‖D.toFun u‖ ≤ 1 := D.maps_ball u hdisk
  refine lt_of_le_of_ne hle ?_
  intro heq
  have hcircle : OnCircle u := (D.proper u hdisk).1 heq
  exact (ne_of_lt hu) hcircle

/-- The equatorial inclusion of the plane into $\mathbb{R}^4$, as a continuous linear map. -/
noncomputable def equatorial : R2 →L[ℝ] R4 :=
  (EuclideanSpace.proj (0 : Fin 2)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
    (EuclideanSpace.proj (1 : Fin 2)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ))

@[category API, AMS 57]
lemma equatorial_apply (u : R2) (i : Fin 4) :
    equatorial u i = if i = 0 then u 0 else if i = 1 then u 1 else 0 := by
  fin_cases i <;> simp [equatorial, EuclideanSpace.proj]

@[category API, AMS 57]
lemma inner_equatorial (u v : R2) : ⟪equatorial u, equatorial v⟫ = ⟪u, v⟫ := by
  simp [PiLp.inner_apply, equatorial_apply, Fin.sum_univ_four, Fin.sum_univ_two]

@[category API, AMS 57]
lemma norm_equatorial (u : R2) : ‖equatorial u‖ = ‖u‖ := by
  have hsq : ‖equatorial u‖ ^ 2 = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq, inner_equatorial]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 hsq

@[category API, AMS 57]
lemma equatorial_injective : Function.Injective equatorial := by
  intro u v h
  have : ‖u - v‖ = 0 := by
    rw [← norm_equatorial, map_sub, h, sub_self, norm_zero]
  exact sub_eq_zero.1 (norm_eq_zero.1 this)

@[category API, AMS 57]
lemma fderiv_equatorial (u : R2) : fderiv ℝ equatorial u = equatorial :=
  equatorial.fderiv

/-- The equatorial unknot. -/
noncomputable def unknot : SmoothKnot where
  toFun := equatorial
  smooth := equatorial.contDiff
  maps_sphere := fun u hu => by simpa [OnCircle, norm_equatorial] using hu
  inj := fun _ _ _ _ h => equatorial_injective h
  immersion := fun u _ => by
    simpa [fderiv_equatorial] using equatorial_injective

/-- The flat equatorial disk bounded by the unknot. -/
noncomputable def unknotDisk : SliceDisk unknot where
  toFun := equatorial
  smooth := equatorial.contDiff
  injective := fun _ _ _ _ h => equatorial_injective h
  immersion := fun u _ => by
    simpa [fderiv_equatorial] using equatorial_injective
  maps_ball := fun u hu => by
    simpa [InDisk, norm_equatorial] using hu
  proper := fun u _ => by
    simp [OnCircle, norm_equatorial]
  boundary := fun _ _ => rfl
  transverse := fun u hu => by
    have hnorm : ⟪equatorial u, equatorial u⟫ = 1 := by
      rw [real_inner_self_eq_norm_sq, norm_equatorial, hu, one_pow]
    simpa [fderiv_equatorial, unknot] using (show ⟪equatorial u, equatorial u⟫ ≠ 0 by
      rw [hnorm]
      norm_num)

@[category API, AMS 57]
lemma radialSq_equatorial (u : R2) : radialSq equatorial u = ‖u‖ ^ 2 := by
  simp [radialSq, norm_equatorial]

@[category API, AMS 57]
lemma fderiv_norm_sq (u : R2) :
    fderiv ℝ (fun x : R2 => ‖x‖ ^ 2) u = (2 : ℝ) • innerSL ℝ u := by
  have h := (hasFDerivAt_id (𝕜 := ℝ) u).norm_sq
  have hfun : (fun x : R2 => ‖id x‖ ^ 2) = fun x => ‖x‖ ^ 2 := rfl
  rw [← hfun, h.fderiv]
  ext v
  simp [innerSL_apply_apply]

/-- The real inner product, as a continuous linear map into the dual. -/
noncomputable def innerCLM : R2 →L[ℝ] R2 →L[ℝ] ℝ where
  toFun := fun v => innerSL ℝ v
  map_add' := fun v w => by
    ext x
    simp
  map_smul' := fun c v => by
    ext x
    simp
  cont := (innerSL ℝ).continuous

@[category API, AMS 57]
lemma fderiv_fderiv_norm_sq (u : R2) :
    fderiv ℝ (fun x : R2 => fderiv ℝ (fun y : R2 => ‖y‖ ^ 2) x) u =
      (2 : ℝ) • innerCLM := by
  have hfun : (fun x : R2 => fderiv ℝ (fun y : R2 => ‖y‖ ^ 2) x) =
      fun x => (2 : ℝ) • innerCLM x := by
    funext x
    rw [fderiv_norm_sq]
    ext v
    simp [innerCLM, innerSL_apply_apply]
  rw [hfun]
  exact ((2 : ℝ) • innerCLM).fderiv

@[category API, AMS 57]
lemma hessian_norm_sq (u v w : R2) :
    hessian (fun x : R2 => ‖x‖ ^ 2) u v w = 2 * ⟪v, w⟫ := by
  rw [hessian, fderiv_fderiv_norm_sq]
  simp [innerCLM, innerSL_apply_apply]

@[category API, AMS 57]
lemma fderiv_norm_sq_eq_zero {u : R2} (h : fderiv ℝ (fun x : R2 => ‖x‖ ^ 2) u = 0) : u = 0 := by
  have happ := congrArg (fun L : R2 →L[ℝ] ℝ => L u) h
  have hinner : (2 : ℝ) * ⟪u, u⟫ = 0 := by
    simpa [fderiv_norm_sq, innerSL_apply_apply] using happ
  have hnorm : ‖u‖ ^ 2 = 0 := by
    have : ⟪u, u⟫ = 0 := by nlinarith
    simpa [real_inner_self_eq_norm_sq] using this
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 hnorm)

@[category API, AMS 57]
lemma not_isLocalMax_norm_sq_zero : ¬ IsLocalMax (fun u : R2 => ‖u‖ ^ 2) 0 := by
  intro h
  have hev : ∀ᶠ x in 𝓝 (0 : R2), ‖x‖ ^ 2 ≤ 0 := by
    change ∀ᶠ x in 𝓝 (0 : R2), ‖x‖ ^ 2 ≤ ‖(0 : R2)‖ ^ 2 at h
    simpa using h
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1 hev
  let x : R2 := EuclideanSpace.single (0 : Fin 2) (ε / 2)
  have hnorm : ‖x‖ = ε / 2 := by
    have hε2 : 0 ≤ ε / 2 := le_of_lt (half_pos hε)
    rw [EuclideanSpace.norm_eq]
    simp [x, PiLp.single_apply, Real.norm_eq_abs, Real.sqrt_sq hε2]
  have hxdist : dist x 0 < ε := by
    simpa [dist_eq_norm, hnorm] using half_lt_self hε
  have hxle : ‖x‖ ^ 2 ≤ 0 := hball hxdist
  have hxpos : 0 < ‖x‖ := by
    rw [hnorm]
    exact half_pos hε
  nlinarith [sq_nonneg ‖x‖]

/-- The equatorial unknot is ribbon. -/
@[category test, AMS 57]
theorem unknot_isRibbon : IsRibbon unknot := by
  refine ⟨unknotDisk, ?_⟩
  intro u hu hcrit
  have hrad : radialSq unknotDisk.toFun = fun x : R2 => ‖x‖ ^ 2 := by
    funext x
    exact radialSq_equatorial x
  have hcrit' : fderiv ℝ (fun x : R2 => ‖x‖ ^ 2) u = 0 := by
    simpa [hrad] using hcrit
  have hu0 : u = 0 := fderiv_norm_sq_eq_zero hcrit'
  subst hu0
  constructor
  · intro v hv
    have hvv : (2 : ℝ) * ⟪v, v⟫ = 0 := by
      simpa [hrad, hessian_norm_sq] using hv v
    have : ‖v‖ ^ 2 = 0 := by
      have hinner : ⟪v, v⟫ = 0 := by nlinarith
      simpa [real_inner_self_eq_norm_sq] using hinner
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 this)
  · simpa [hrad] using not_isLocalMax_norm_sq_zero

/-- The equatorial unknot is smoothly slice. -/
@[category test, AMS 57]
theorem unknot_isSmoothlySlice : IsSmoothlySlice unknot :=
  IsRibbon.isSmoothlySlice unknot_isRibbon

end FoxSliceRibbonConjecture
