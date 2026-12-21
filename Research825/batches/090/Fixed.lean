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
import FormalConjectures.Wikipedia.Mandelbrot

/-! Quadratic fixed-point parameters, including the strict multiplier cutoff. -/

namespace Batch090

open Mandelbrot Function

theorem fixed_iff (z c : ℂ) :
    IsAttractingCycle (fun x : ℂ ↦ x ^ 2 + c) 1 z ↔ c = z - z ^ 2 ∧ ‖2 * z‖ < 1 := by
  have hd : HasDerivAt (fun x : ℂ ↦ x ^ 2 + c) (2 * z) z := by
    simpa using ((hasDerivAt_id' z).pow 2).add_const c
  simp only [IsAttractingCycle, IsPeriodicPt, IsFixedPt, iterate_one]
  constructor
  · rintro ⟨_, h, _, h'⟩
    rw [hd.deriv] at h'
    exact ⟨by linear_combination h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨by decide, by linear_combination h, hd.differentiableAt, by rw [hd.deriv]; exact h'⟩

#print axioms fixed_iff

end Batch090
