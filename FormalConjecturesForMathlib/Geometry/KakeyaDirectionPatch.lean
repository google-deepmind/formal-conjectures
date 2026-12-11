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

public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Topology.MetricSpace.HausdorffDimension

/-!
# Passing from compact to closed Kakeya sets

A compact set realizes a closed set of directions. A Baire-category argument yields an open
patch of directions in a compact truncation of a closed Kakeya set. Finitely many rotations
then turn that truncation into a compact Kakeya set without increasing Hausdorff dimension.
This is the closed-set case of the reduction in
[Keleti and Máthé, Sections 2.1–2.3](https://arxiv.org/abs/2203.15731).
-/

@[expose] public section

open Set Metric
open scoped InnerProductSpace

namespace KakeyaDirectionPatch

variable {n : ℕ}
local notation "E" => EuclideanSpace ℝ (Fin n)

/-- The oriented unit directions realized by unit segments in `K`. -/
def Directions (K : Set E) : Set E :=
  {v | ‖v‖ = 1 ∧ ∃ a : E, ∀ t : ℝ, t ∈ Icc (0 : ℝ) 1 → a + t • v ∈ K}

/-- If a compact set realizes a nonempty relatively open patch of unit directions,
a finite union of isometric images of it is a compact Kakeya set of no larger
Hausdorff dimension. -/
theorem compact_kakeya_of_open_direction_patch {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hne : (U ∩ sphere (0 : E) 1).Nonempty)
    (hpatch : U ∩ sphere (0 : E) 1 ⊆ Directions K) :
    ∃ B : Set E, IsCompact B ∧ Directions B = sphere (0 : E) 1 ∧ dimH B ≤ dimH K := by
  classical
  obtain ⟨u, huU, hus⟩ := hne
  have hu : ‖u‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hus
  let rot (v : E) : E ≃ₗᵢ[ℝ] E :=
    Submodule.reflection (ℝ ∙ (u - v))ᗮ
  let W (v : E) : Set E := (rot v).symm ⁻¹' U
  have hWo (v : E) : IsOpen (W v) := hU.preimage (rot v).symm.continuous
  have hcover : sphere (0 : E) 1 ⊆ ⋃ v : E, W v := by
    intro v hv
    have hv' : ‖v‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hv
    have hrot : rot v u = v := Submodule.reflection_sub (hu.trans hv'.symm)
    apply mem_iUnion.2
    refine ⟨v, ?_⟩
    change (rot v).symm v ∈ U
    have hback : (rot v).symm v = u := (rot v).symm_apply_eq.2 hrot.symm
    simpa only [hback] using huU
  obtain ⟨s, hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover W hWo hcover
  let B : Set E := ⋃ v : s, rot v '' K
  refine ⟨B, isCompact_iUnion (fun v : s => hK.image (rot v).continuous), ?_, ?_⟩
  · ext x
    refine ⟨fun hx => by simpa [mem_sphere, dist_zero_right] using hx.1, fun hx => ?_⟩
    have hxn : ‖x‖ = 1 := by simpa [mem_sphere, dist_zero_right] using hx
    obtain ⟨v, hv⟩ := mem_iUnion.1 (hs hx)
    obtain ⟨hvs, hxW⟩ := mem_iUnion.1 hv
    have hdir : (rot v).symm x ∈ Directions K :=
      hpatch ⟨hxW, by simpa [mem_sphere, dist_zero_right] using hxn⟩
    obtain ⟨_, a, ha⟩ := hdir
    refine ⟨hxn, rot v a, fun t ht => mem_iUnion.2 ⟨⟨v, hvs⟩, ?_⟩⟩
    exact ⟨a + t • (rot v).symm x, ha t ht, by simp⟩
  · change dimH (⋃ v : s, rot v '' K) ≤ dimH K
    rw [dimH_iUnion]
    exact iSup_le fun v => (rot v).isometry.dimH_image K |>.le

/-- The affine-segment formulation used by Formal Conjectures and Numina. -/
theorem mem_directions_iff {v : E} {K : Set E} :
    v ∈ Directions K ↔ ‖v‖ = 1 ∧ ∃ a : E, affineSegment ℝ a (a + v) ⊆ K := by
  have hline (a : E) (t : ℝ) :
      AffineMap.lineMap a (a + v) t = a + t • v := by
    rw [AffineMap.lineMap_apply]
    simp [add_comm]
  constructor
  · rintro ⟨hv, a, ha⟩
    refine ⟨hv, a, ?_⟩
    rintro _ ⟨t, ht, rfl⟩
    simpa only [hline] using ha t ht
  · rintro ⟨hv, a, ha⟩
    refine ⟨hv, a, fun t ht => ?_⟩
    exact ha ⟨t, ht, hline a t⟩

/-- If the compact Kakeya conjecture holds in this dimension, a compact set
with a nonempty open direction patch already has full Hausdorff dimension. -/
theorem dimH_eq_of_compact_direction_patch {K U : Set E}
    (hK : IsCompact K) (hU : IsOpen U) (hne : (U ∩ sphere (0 : E) 1).Nonempty)
    (hpatch : U ∩ sphere (0 : E) 1 ⊆ Directions K)
    (hcompact : ∀ B : Set E, IsCompact B →
      (∀ v : E, ‖v‖ = 1 → ∃ a : E, affineSegment ℝ a (a + v) ⊆ B) →
      dimH B = n) :
    dimH K = n := by
  obtain ⟨B, hBc, hBd, hle⟩ := compact_kakeya_of_open_direction_patch hK hU hne hpatch
  have hB : dimH B = n := hcompact B hBc fun v hv => by
    have hvs : v ∈ sphere (0 : E) 1 := by simpa [mem_sphere, dist_zero_right] using hv
    exact (mem_directions_iff.mp (hBd ▸ hvs)).2
  have hupper : dimH K ≤ n := by
    calc
      dimH K ≤ dimH (univ : Set E) := dimH_mono (subset_univ K)
      _ = n := by rw [Real.dimH_univ_eq_finrank]; simp
  exact le_antisymm hupper (hB ▸ hle)

/-- The set of unit directions realized by a compact set is closed. -/
theorem isClosed_directions {K : Set E} (hK : IsCompact K) : IsClosed (Directions K) := by
  let A : Set (E × E) := ⋂ t ∈ Icc (0 : ℝ) 1, {z | z.1 + t • z.2 ∈ K}
  have hA : IsClosed A := by
    apply isClosed_iInter
    intro t
    apply isClosed_iInter
    intro _
    exact hK.isClosed.preimage (continuous_fst.add ((continuous_const (y := t)).smul continuous_snd))
  have hC : IsCompact ((K ×ˢ sphere (0 : E) 1) ∩ A) :=
    (hK.prod (isCompact_sphere (0 : E) 1)).inter_right hA
  suffices h : Directions K = Prod.snd '' ((K ×ˢ sphere (0 : E) 1) ∩ A) by
    rw [h]
    exact (hC.image continuous_snd).isClosed
  ext v
  constructor
  · rintro ⟨hv, a, ha⟩
    have hvs : v ∈ sphere (0 : E) 1 := by simpa [mem_sphere, dist_zero_right] using hv
    have ha₀ : a ∈ K := by simpa using ha 0 (by norm_num)
    exact ⟨(a, v), ⟨⟨ha₀, hvs⟩, by simpa [A] using ha⟩, rfl⟩
  · rintro ⟨⟨a, v⟩, ⟨⟨_, hv⟩, ha⟩, rfl⟩
    exact ⟨by simpa [mem_sphere, dist_zero_right] using hv, a, by simpa [A] using ha⟩

/-- Any closed Kakeya set realizes an open set of directions in one compact truncation. -/
theorem exists_compact_open_direction_patch {S : Set E} (hS : IsClosed S)
    (hunit : (sphere (0 : E) 1).Nonempty)
    (hdir : sphere (0 : E) 1 ⊆ Directions S) :
    ∃ K U : Set E, K ⊆ S ∧ IsCompact K ∧ IsOpen U ∧
      (U ∩ sphere (0 : E) 1).Nonempty ∧ U ∩ sphere (0 : E) 1 ⊆ Directions K := by
  let K (m : ℕ) := S ∩ closedBall (0 : E) (m : ℝ)
  have hK (m : ℕ) : IsCompact (K m) :=
    (isCompact_closedBall (0 : E) (m : ℝ)).inter_left hS
  let D (m : ℕ) : Set (sphere (0 : E) 1) := Subtype.val ⁻¹' Directions (K m)
  have dc (m : ℕ) : IsClosed (D m) := (isClosed_directions (hK m)).preimage continuous_subtype_val
  have dcover : (⋃ m, D m) = univ := by
    apply eq_univ_of_forall
    intro v
    obtain ⟨hv, a, ha⟩ := hdir v.prop
    obtain ⟨m, hm⟩ := exists_nat_gt (‖a‖ + 1)
    refine mem_iUnion.2 ⟨m, hv, a, fun t ht => ⟨ha t ht, ?_⟩⟩
    rw [mem_closedBall, dist_zero_right]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul, hv, mul_one, Real.norm_eq_abs, abs_of_nonneg ht.1]
    linarith [ht.2]
  let : Nonempty (sphere (0 : E) 1) := hunit.coe_sort
  let : CompleteSpace (sphere (0 : E) 1) := isClosed_sphere.completeSpace_coe
  obtain ⟨m, hm⟩ := nonempty_interior_of_iUnion_of_closed dc dcover
  obtain ⟨U, ho, hU⟩ := isOpen_induced_iff.1 (isOpen_interior (s := D m))
  refine ⟨K m, U, inter_subset_left, hK m, ho, ?_, ?_⟩
  · obtain ⟨v, hv⟩ := hm
    rw [← hU] at hv
    exact ⟨v.val, hv, v.prop⟩
  · rintro v ⟨hvU, hvs⟩
    have hv' : (⟨v, hvs⟩ : sphere (0 : E) 1) ∈ Subtype.val ⁻¹' U := hvU
    rw [hU] at hv'
    exact (interior_subset hv' : (⟨v, hvs⟩ : sphere (0 : E) 1) ∈ D m)

/-- A closed Kakeya set has full dimension if every compact Kakeya set does. -/
theorem dimH_eq_of_closed_kakeya {S : Set E} (hS : IsClosed S)
    (hunit : (sphere (0 : E) 1).Nonempty)
    (hdir : ∀ v : E, ‖v‖ = 1 → ∃ a : E, affineSegment ℝ a (a + v) ⊆ S)
    (hcompact : ∀ B : Set E, IsCompact B →
      (∀ v : E, ‖v‖ = 1 → ∃ a : E, affineSegment ℝ a (a + v) ⊆ B) →
      dimH B = n) : dimH S = n := by
  have hdirs : sphere (0 : E) 1 ⊆ Directions S := fun v hv =>
    mem_directions_iff.mpr ⟨by simpa [mem_sphere, dist_zero_right] using hv, hdir v (by
      simpa [mem_sphere, dist_zero_right] using hv)⟩
  obtain ⟨K, U, hKS, hK, hU, hne, hpatch⟩ := exists_compact_open_direction_patch hS hunit hdirs
  have hlower : (n : ENNReal) ≤ dimH S :=
    (dimH_eq_of_compact_direction_patch hK hU hne hpatch hcompact) ▸ dimH_mono hKS
  refine le_antisymm ((dimH_mono (subset_univ S)).trans ?_) hlower
  rw [Real.dimH_univ_eq_finrank]
  simp

end KakeyaDirectionPatch
