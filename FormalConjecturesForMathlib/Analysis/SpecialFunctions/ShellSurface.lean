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

open MeasureTheory

/-! Surface-density CDF for the Yang-Mills mass-gap UV engine.

The Lebesgue volume of the closed ball of radius R in R^3 is
`(4/3)·pi·R^3`. This module states the equivalent "surface-density CDF"
form: the ball volume equals `4·pi` times the integral of the surface
area `rho^2` over `[0, R]`, i.e.

    vol(ball R) = 4·pi * ∫₀^R rho^2 drho

This is the coarea kernel step that converts the 3-D ball CDF
(`PushforwardNorm.volume_subnormBall_finThree`) into the 1-D surface
density integral consumed by the radial reduction of the Wick-profile
shell integrals. No coarea theorem, no Bessel function: just the
polynomial antiderivative (Mathlib's `integral_pow`) and ring
normalization. -/
namespace ShellSurface

/-- The volume of the closed ball of radius `R` in `ℝ³` equals
    `4·pi` times the integral of `rho^2` over `[0, R]`:
    `4·pi * ∫₀ᴿ ρ² dρ = (4/3)·π·R³`. -/
theorem ballVolume_eq_surfaceCDF (R : ℝ) :
    4 * Real.pi * (∫ ρ in (0)..R, ρ ^ 2) = (4 / 3) * Real.pi * R ^ 3 := by
  rw [integral_pow (a := 0) (b := R) (n := 2)]
  ring

/-- The volume of the spherical shell (annulus) between radii `a` and
    `b` in `ℝ³` equals `4·pi` times the integral of `rho^2` over
    `[a, b]`: `4·pi * ∫ₐᵇ ρ² dρ = (4/3)·π·(b³ − a³)`. -/
theorem shellVolume_eq_surfaceCDF (a b : ℝ) :
    4 * Real.pi * (∫ ρ in a..b, ρ ^ 2) = (4 / 3) * Real.pi * (b ^ 3 - a ^ 3) := by
  rw [integral_pow (a := a) (b := b) (n := 2)]
  ring

end ShellSurface
