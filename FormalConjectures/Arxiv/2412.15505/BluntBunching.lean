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
# Bunching in the Rochet–Choné square model

Buyers' types are uniform on the square $\Omega_a = (a,a+1)^2$. A buyer of type $x$ values
product $q$ at $x \cdot q$, and the monopolist produces it at cost $\lVert q\rVert^2/2$.
The optimal allocation is the gradient of the optimal indirect utility.

*Reference:* R. J. McCann, C. Rankin, and K. S. Zhang,
[The monopolist's free boundary problem in the plane](https://arxiv.org/abs/2412.15505v4),
equations (1) and (11) and Remarks 1.4, 1.9, and 7.7.
-/

@[expose] public section

open Set
open scoped ENNReal

namespace Arxiv.«2412.15505»

local notation "Plane" => EuclideanSpace ℝ (Fin 2)

/-- The open square of buyer types. -/
def square (a : ℝ) : Set Plane := {x | ∀ i, a < x i ∧ x i < a + 1}

/-- The admissible indirect utilities are nonnegative, convex, and lower semicontinuous on the
closed square. -/
def IsAdmissible (a : ℝ) (u : Plane → ℝ) : Prop :=
  Economics.PlanarScreening.IsAdmissible (square a) u

/-- The nonnegative objective in equation (1), integrated over the open square. -/
noncomputable def objective (a : ℝ) (u : Plane → ℝ) : ℝ≥0∞ :=
  Economics.PlanarScreening.objective (square a) u

/-- An admissible utility that minimizes the objective among all admissible utilities. -/
def IsMinimizer (a : ℝ) (u : Plane → ℝ) : Prop :=
  Economics.PlanarScreening.IsMinimizer (square a) u

/-- The $C^{1,1}$ condition up to the boundary, expressed using derivatives within the closed
square. -/
def HasBoundaryRegularity (a : ℝ) (u : Plane → ℝ) : Prop :=
  DifferentiableOn ℝ u (closure (square a)) ∧
    ∃ K, LipschitzOnWith K (gradientWithin u (closure (square a))) (closure (square a))

/-- The types in the closed square that receive allocation $q$. -/
def allocationFiber (a : ℝ) (u : Plane → ℝ) (q : Plane) : Set Plane :=
  Economics.PlanarScreening.allocationFiber (square a) u q

/-- Blunt bunching occurs when a one-dimensional fiber of the allocation meets the boundary in
exactly two points. -/
def HasBluntBunching (a : ℝ) (u : Plane → ℝ) : Prop :=
  ∃ q : Plane,
    let fiber := allocationFiber a u q
    Module.finrank ℝ (affineSpan ℝ fiber).direction = 1 ∧
      (fiber ∩ frontier (square a)).encard = 2

/-- The targeted-bunching region $\Omega_1^+$ consists of interior types with $x_1>x_2$ whose
allocation fiber is one-dimensional and meets the boundary at exactly one point. -/
def targetedBunchingRegion (a : ℝ) (u : Plane → ℝ) : Set Plane :=
  {x ∈ square a | x 1 < x 0 ∧
    let fiber := allocationFiber a u (gradientWithin u (closure (square a)) x)
    Module.finrank ℝ (affineSpan ℝ fiber).direction = 1 ∧
      (fiber ∩ frontier (square a)).encard = 1}

/-- For every $a \ge 0$, the optimal indirect utility on $(a,a+1)^2$ is $C^{1,1}$ up to the
boundary, as conjectured in Remark 1.9. -/
@[category research open, AMS 35 49 91]
theorem boundary_regularity (a : ℝ) (ha : 0 ≤ a) (u : Plane → ℝ)
    (hu : IsMinimizer a u) : HasBoundaryRegularity a u := by
  sorry

/-- There is a single positive cutoff for blunt bunching. For $a > 0$, a $C^{1,1}$ minimizer has
blunt bunching exactly when $a$ is strictly above this cutoff (Remark 7.7). -/
@[category research open, AMS 35 49 91]
theorem blunt_bunching_threshold :
    ∃ a₀ > (0 : ℝ), ∀ (a : ℝ) (u : Plane → ℝ),
      0 < a → IsMinimizer a u → HasBoundaryRegularity a u →
        (HasBluntBunching a u ↔ a₀ < a) := by
  sorry

/-- For $a>0$, the targeted-bunching region $\Omega_1^+$ of a $C^{1,1}$ minimizer is convex,
as conjectured in Remark 1.4. The region is empty at $a=0$ by Theorem 1.5. -/
@[category research open, AMS 35 49 91]
theorem targeted_bunching_region_convex (a : ℝ) (ha : 0 < a) (u : Plane → ℝ)
    (hu : IsMinimizer a u) (hr : HasBoundaryRegularity a u) :
    Convex ℝ (targetedBunchingRegion a u) := by
  sorry

end Arxiv.«2412.15505»
