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

import Mathlib

noncomputable section

open MeasureTheory Set

/-!
# UV exponential kernel for the Yang–Mills mass-gap branch

The short-distance (UV) limit of the two-trace correlation on the mass-gap
branch `R1.H2.R2.H2.R1.H4.R1.H2` is governed by the shell integral of a
mass-shell mode kernel.  After the radial energy substitution the shell
reduces to a one-dimensional exponential kernel on the positive half-line;
the integer-power form of that kernel is the gamma-kernel power law
`(1 / r)^(n + 1) · n!` that produces the `r^(-(n + 1))` UV scaling.  At
`n = 7` this is the `r^(-8)` factor of the mass-gap limit
`3 · finrank(𝔤) / π⁴`.

This file locks that one-dimensional kernel as a reusable corollary of the
complex gamma-kernel identity `integral_cpow_mul_exp_neg_mul_Ioi`, with the
integer exponent made explicit.  It is a thin, axiom-free bridge: no Bessel
function, no coarea theorem, no new analysis — only the existing gamma
integral and the factorial identity `Γ (n + 1) = n!`.
-/

namespace YangMillsUV

/-- The one-dimensional integer-power exponential UV kernel on the positive
half-line, in the form the gamma kernel gives directly:
`∫_0^∞ t^n e^{-(r t)} dt = (1 / r)^(n + 1) · n!` for `n : ℕ`, `r > 0`.
The integrand is real-embedded (an integer power of a positive real and the
real exponential), so the complex value carries the real result.  This is
the `r^(-(n + 1))` power law that a mass-shell mode shell integral reduces
to under the radial substitution; it is the reusable engine block of the
mass-gap UV limit. -/
theorem uvKernelIntPow (n : ℕ) (r : ℝ) (hr : 0 < r) :
    ∫ (t : ℝ) in {x : ℝ | 0 < x}, t ^ ((n + 1 : ℂ) - 1) * Complex.exp (-(r * t)) =
      (1 / r : ℂ) ^ (n + 1 : ℂ) * (Nat.factorial n : ℂ) := by
  have hc : ∫ (t : ℝ) in {x : ℝ | 0 < x}, t ^ ((n + 1 : ℂ) - 1) * Complex.exp (-(r * t)) =
      (1 / r : ℂ) ^ (n + 1 : ℂ) * Complex.Gamma (n + 1 : ℂ) :=
    Complex.integral_cpow_mul_exp_neg_mul_Ioi (a := (n + 1 : ℂ)) (r := r) (by norm_cast; exact Nat.zero_lt_succ n) hr
  rw [hc, Complex.Gamma_nat_eq_factorial n]

end YangMillsUV
