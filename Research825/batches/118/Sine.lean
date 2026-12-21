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
import FormalConjectures.Wikipedia.Transcendental

/-! Transfer from the complex exponential to a real sine. -/

namespace Batch118

theorem sine_transfer (x : ℝ)
    (ht : Transcendental ℚ (Complex.exp ((x : ℂ) * Complex.I))) :
    Transcendental ℚ (Real.sin x) := by
  intro hs
  have ha : IsAlgebraic ℚ (Complex.sin (x : ℂ)) := by
    rw [← Complex.ofReal_sin]
    exact IsAlgebraic.algebraMap (A := ℂ) hs
  have hi : IsAlgebraic ℚ Complex.I := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [Complex.I_sq]
    exact (isAlgebraic_one (R := ℚ) (A := ℂ)).neg
  have hc : IsAlgebraic ℚ (Complex.cos (x : ℂ)) := by
    apply IsAlgebraic.of_pow (n := 2) (by decide)
    rw [show Complex.cos (x : ℂ) ^ 2 = 1 - Complex.sin (x : ℂ) ^ 2 by
      linear_combination Complex.sin_sq_add_cos_sq (x : ℂ)]
    rw [sq]
    exact (isAlgebraic_one (R := ℚ) (A := ℂ)).sub (ha.mul ha)
  apply ht
  rw [Complex.exp_mul_I]
  exact hc.add (ha.mul hi)

theorem at_e (ht : Transcendental ℚ (Complex.exp ((Real.exp 1 : ℂ) * Complex.I))) :
    Transcendental ℚ (Real.sin (Real.exp 1)) :=
  sine_transfer _ ht

#print axioms sine_transfer
#print axioms at_e

end Batch118
