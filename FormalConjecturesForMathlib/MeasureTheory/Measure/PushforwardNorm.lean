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
import Mathlib

open Metric ENNReal MeasureTheory

/-! Radius-distribution seed for the Yang-Mills mass-gap UV engine.

A radial 3-D shell integral is carried by the "radius distribution", whose
cumulative distribution is the Lebesgue volume of the ball of radius `a`
in `R^3`, namely `(4/3) * pi * a^3` (the `dim = 3` case of
`EuclideanSpace.volume_closedBall`). This is the irreducible kernel object
consumed by spherical (coarea) reductions. No coarea theorem, no Bessel
function, no new analysis: a thin bridge on top of Mathlib's ball-volume
and set-identity lemmas. -/
namespace PushforwardNorm

variable {a : ℝ}

/-- `{x : R^3 | ‖x‖ ≤ a}` is the closed ball of radius `a` around `0`. -/
theorem subnormBall_eq_closedBall :
    {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ a} =
      closedBall (0 : EuclideanSpace ℝ (Fin 3)) a := by
  ext x
  simp only [Set.mem_ofPred_eq, Metric.closedBall]
  rw [dist_eq_norm, sub_zero]

/-- **Radius CDF in R^3.** The Lebesgue measure of `{x | ‖x‖ ≤ a}` is
`(4/3) * pi * a^3` as an `ENNReal` value (both sides are `0` when
`a < 0`). This cumulative-distribution identity is the irreducible seed
that spherical reductions of a 3-D shell integral consume. -/
theorem volume_subnormBall_finThree :
    volume {x : EuclideanSpace ℝ (Fin 3) | ‖x‖ ≤ a} =
      ENNReal.ofReal a ^ 3 * ENNReal.ofReal (Real.pi * 4 / 3) := by
  rw [subnormBall_eq_closedBall,
      EuclideanSpace.volume_closedBall_fin_three (0 : EuclideanSpace ℝ (Fin 3)) a]

end PushforwardNorm
