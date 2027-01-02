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

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Planar quadratic-cost screening

The monopolist chooses a nonnegative convex indirect utility. Its gradient gives
the allocation. The allocation fibers describe where different types receive the
same allocation.

* McCann, Rankin, and Zhang, [The monopolist's free boundary problem in the plane,
  equation (1)](https://arxiv.org/abs/2412.15505v4).
-/

@[expose] public section

open MeasureTheory Set
open scoped ContDiff ENNReal RealInnerProductSpace

namespace Economics.PlanarScreening

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- A type domain is a nonempty bounded open convex subset of the nonnegative quadrant. -/
def IsTypeDomain (X : Set Plane) : Prop :=
  X.Nonempty ∧ IsOpen X ∧ Bornology.IsBounded X ∧ Convex ℝ X ∧ X ⊆ {x | ∀ i, 0 ≤ x i}

/-- An admissible indirect utility is nonnegative, convex, and lower semicontinuous on the
closed type domain. -/
def IsAdmissible (X : Set Plane) (u : Plane → ℝ) : Prop :=
  (∀ x ∈ closure X, 0 ≤ u x) ∧ ConvexOn ℝ (closure X) u ∧ LowerSemicontinuousOn u (closure X)

/-- The nonnegative objective in equation (1), integrated over the type domain. -/
noncomputable def objective (X : Set Plane) (u : Plane → ℝ) : ℝ≥0∞ :=
  ∫⁻ x in X, ENNReal.ofReal (‖gradient u x - x‖ ^ 2 / 2 + u x)

/-- An admissible utility that minimizes the objective among all admissible utilities. -/
def IsMinimizer (X : Set Plane) (u : Plane → ℝ) : Prop :=
  IsAdmissible X u ∧ IsMinOn (objective X) {v | IsAdmissible X v} u

/-- The types in the closed domain that receive allocation $q$. -/
def allocationFiber (X : Set Plane) (u : Plane → ℝ) (q : Plane) : Set Plane :=
  {x ∈ closure X | gradientWithin u (closure X) x = q}

/-- The allocation fiber containing the type $x$ in the closed domain. -/
noncomputable def leaf (X : Set Plane) (u : Plane → ℝ) (x : Plane) : Set Plane :=
  allocationFiber X u (gradientWithin u (closure X) x)

/-- The customization region $\Omega_2$ consists of types in the closed domain that are the
only members of their allocation fibers. -/
def customizationRegion (X : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x ∈ closure X | leaf X u x = {x}}

/-- The bunching region consists of types whose allocation fiber has affine dimension one. -/
def bunchingRegion (X : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x ∈ closure X | Module.finrank ℝ (affineSpan ℝ (leaf X u x)).direction = 1}

/-- An outward normal at $x$ is a unit vector whose supporting half-plane through $x$
contains the domain. -/
def IsOutwardUnitNormal (X : Set Plane) (x n : Plane) : Prop :=
  x ∈ frontier X ∧ ‖n‖ = 1 ∧ ∀ y ∈ X, ⟪y - x, n⟫ ≤ 0

/-- Smooth points of the boundary, described locally by a smooth equation with nonzero
gradient. -/
def smoothBoundary (X : Set Plane) : Set Plane :=
  {x ∈ frontier X | ∃ (r : ℝ) (f : Plane → ℝ), 0 < r ∧
    ContDiffOn ℝ ∞ f (Metric.ball x r) ∧ gradient f x ≠ 0 ∧
      frontier X ∩ Metric.ball x r = {y ∈ Metric.ball x r | f y = 0}}

/-- Tame bunches meet the boundary at a single smooth point where the allocation distortion
has a positive outward normal component. -/
def tameBunchingRegion (X : Set Plane) (u : Plane → ℝ) : Set Plane :=
  {x ∈ bunchingRegion X u | ∃ x₀ ∈ smoothBoundary X, ∃ n,
    leaf X u x ∩ frontier X = {x₀} ∧ IsOutwardUnitNormal X x₀ n ∧
      0 < ⟪gradientWithin u (closure X) x₀ - x₀, n⟫}

/-- A type in the closed domain belongs to its own allocation fiber. -/
theorem mem_leaf {X : Set Plane} {u : Plane → ℝ} {x : Plane} (hx : x ∈ closure X) :
    x ∈ leaf X u x :=
  ⟨hx, rfl⟩

end Economics.PlanarScreening
