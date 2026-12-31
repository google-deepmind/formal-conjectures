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

public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

@[expose] public section

/-!
# Packings of convex bodies and packing density

This file provides a dimension-independent API for packings of convex bodies in Euclidean spaces
(and more generally normed real vector spaces equipped with a measure and an exhausting family of
balls), including packing ratios, upper/lower densities, density existence, and optimal packing
density.
-/

namespace EuclideanPacking

open MeasureTheory

/-- A **convex body** is a compact convex set with nonempty interior. -/
def IsConvexBody {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (K : Set E) : Prop :=
  Convex ℝ K ∧ IsCompact K ∧ (interior K).Nonempty

/-- A **packing** is a family of convex bodies with pairwise disjoint interiors. -/
def IsPacking {E : Type*} [TopologicalSpace E] [AddCommMonoid E] [Module ℝ E]
    (P : Set (Set E)) : Prop :=
  (∀ K' ∈ P, IsConvexBody K') ∧ P.Pairwise fun A B ↦ Disjoint (interior A) (interior B)

/-- The fraction of the exhausting region `ball r` covered by `P`, in `[0, ∞]`. -/
noncomputable def packingRatio {E : Type*} [MeasureSpace E]
    (ball : ℝ → Set E) (P : Set (Set E)) (r : ℝ) : ENNReal :=
  (∑' K' : P, volume ((K' : Set E) ∩ ball r)) / volume (ball r)

/-- The upper density of a packing, the `limsup` of `packingRatio ball P r` as `r → ∞`. -/
noncomputable def upperDensity {E : Type*} [MeasureSpace E]
    (ball : ℝ → Set E) (P : Set (Set E)) : ENNReal :=
  Filter.limsup (packingRatio ball P) Filter.atTop

/-- The lower density of a packing, the `liminf` of `packingRatio ball P r` as `r → ∞`. -/
noncomputable def lowerDensity {E : Type*} [MeasureSpace E]
    (ball : ℝ → Set E) (P : Set (Set E)) : ENNReal :=
  Filter.liminf (packingRatio ball P) Filter.atTop

/-- The density of `P` exists if the upper density is finite and equals the lower density. -/
def HasDensity {E : Type*} [MeasureSpace E] (ball : ℝ → Set E) (P : Set (Set E)) : Prop :=
  upperDensity ball P ≠ ⊤ ∧ upperDensity ball P = lowerDensity ball P

/-- The density of a packing. It is meaningful when `HasDensity ball P` holds. -/
noncomputable def packingDensity {E : Type*} [MeasureSpace E]
    (ball : ℝ → Set E) (P : Set (Set E)) : ℝ :=
  (upperDensity ball P).toReal

/-- `K'` is a **congruent copy** of `K` in `EuclideanSpace ℝ (Fin n)` if `K' = {f(x) + b | x ∈ K}`
for a linear isometry `f` and a translation vector `b`. -/
def IsCongruentCopy {n : ℕ} (K K' : Set (EuclideanSpace ℝ (Fin n))) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin n) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n),
    ∃ b : EuclideanSpace ℝ (Fin n), K' = (fun x ↦ f x + b) '' K

/-- A packing by congruent copies of `K` in `EuclideanSpace ℝ (Fin n)`. -/
def IsPackingOfCopies {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n)))
    (P : Set (Set (EuclideanSpace ℝ (Fin n)))) : Prop :=
  IsPacking P ∧ ∀ K' ∈ P, IsCongruentCopy K K'

/-- The **optimal packing density** `δ(K)` of a set `K` in `EuclideanSpace ℝ (Fin n)`: the
supremum of packing densities over packings by congruent copies of `K` whose density exists. -/
noncomputable def optimalPackingDensity {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) : ℝ :=
  sSup {d | ∃ P, IsPackingOfCopies K P ∧ HasDensity (Metric.closedBall 0) P ∧
    packingDensity (Metric.closedBall 0) P = d}

/-- Every closed ball of positive radius in `EuclideanSpace ℝ (Fin n)` is a convex body. -/
theorem isConvexBody_closedBall {n : ℕ} {r : ℝ} (hr : 0 < r) :
    IsConvexBody (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) r) :=
  ⟨convex_closedBall 0 r, isCompact_closedBall 0 r,
    ⟨0, interior_maximal Metric.ball_subset_closedBall Metric.isOpen_ball
      (Metric.mem_ball_self hr)⟩⟩

/-- Every set is a congruent copy of itself. -/
theorem isCongruentCopy_self {n : ℕ} (K : Set (EuclideanSpace ℝ (Fin n))) :
    IsCongruentCopy K K :=
  ⟨LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin n)), 0, by simp⟩

/-- A single copy of a convex body is a packing of that body. -/
theorem isPackingOfCopies_singleton {n : ℕ} {K : Set (EuclideanSpace ℝ (Fin n))}
    (hK : IsConvexBody K) : IsPackingOfCopies K {K} :=
  ⟨⟨fun K' hK' ↦ by rw [Set.mem_singleton_iff.1 hK']; exact hK, Set.pairwise_singleton _ _⟩,
    fun K' hK' ↦ by rw [Set.mem_singleton_iff.1 hK']; exact isCongruentCopy_self K⟩

end EuclideanPacking
