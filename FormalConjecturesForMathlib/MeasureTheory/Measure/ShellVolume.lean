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

/-! The Lebesgue volume of a spherical shell in `R^3` as a surface-density integral.

`volume_shell_eq_surfaceCDF` states that the Lebesgue volume of the closed
spherical shell of radii `a` and `b` in `R^3` equals `4·pi` times the
integral of the surface density `rho^2` over `[a, b]`:

    vol(Ḃ₀ b \ Ḃ₀ a) = ofReal (4·pi · ∫ₐᵇ ρ² dρ)

This is the coarea kernel brick for the spherical (UV) reduction of the
Yang-Mills mass-gap engine.  It combines Mathlib's `measure_sdiff` (a shell
is a difference of two balls), `EuclideanSpace.volume_closedBall_fin_three`
(each ball has volume `(4/3)·pi·r^3`), the `ENNReal` field laws, and
`integral_pow`.  No coarea theorem and no Bessel function are needed: the
shell volume is exactly the 1-D surface-density integral.  The domain
restriction `0 ≤ a ≤ b` is necessary, because a negative radius collapses
the inner ball to the empty set, and the nonnegativity is what lets the
`ENNReal.ofReal` field laws and `ENNReal.ofReal_sub` apply. -/
namespace ShellVolume

/-- The Lebesgue volume of the closed spherical shell of radii `a` and `b`
    in `R^3` equals `4·pi` times the surface-density integral `∫ₐᵇ ρ² dρ`
    (as an `ENNReal` value): `vol(Ḃ₀ b \ Ḃ₀ a) = ofReal (4·π · ∫ₐᵇ ρ² dρ)`. -/
theorem volume_shell_eq_surfaceCDF {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) b \
             closedBall (0 : EuclideanSpace ℝ (Fin 3)) a)
      = ENNReal.ofReal (4 * Real.pi * (∫ ρ in a..b, ρ ^ 2)) := by
  have hb : 0 ≤ b := ha.trans hab
  have hsub : closedBall (0 : EuclideanSpace ℝ (Fin 3)) a
      ⊆ closedBall (0 : EuclideanSpace ℝ (Fin 3)) b :=
    closedBall_subset_closedBall hab
  have hfin : volume (closedBall (0 : EuclideanSpace ℝ (Fin 3)) a) < ∞ := by
    rw [EuclideanSpace.volume_closedBall_fin_three]
    exact ENNReal.mul_lt_top (ENNReal.pow_lt_top ENNReal.ofReal_lt_top)
      ENNReal.ofReal_lt_top
  have hnull : NullMeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin 3)) a) volume :=
    (measurableSet_closedBall :
      MeasurableSet (closedBall (0 : EuclideanSpace ℝ (Fin 3)) a)).nullMeasurableSet
  have hC : 0 ≤ Real.pi * 4 / 3 := by positivity
  rw [measure_sdiff hsub hnull (ne_of_lt hfin),
      EuclideanSpace.volume_closedBall_fin_three,
      EuclideanSpace.volume_closedBall_fin_three,
      ← ENNReal.ofReal_pow hb 3,
      ← ENNReal.ofReal_pow ha 3,
      ← ENNReal.ofReal_mul (pow_nonneg hb 3),
      ← ENNReal.ofReal_mul (pow_nonneg ha 3),
      ← ENNReal.ofReal_sub (b ^ 3 * (Real.pi * 4 / 3))
          (mul_nonneg (pow_nonneg ha 3) hC)]
  have hI : (∫ ρ in a..b, ρ ^ 2 : ℝ) = (b ^ 3 - a ^ 3) / 3 := by
    rw [integral_pow (n := 2)]
    ring
  rw [hI]
  congr
  ring

end ShellVolume
