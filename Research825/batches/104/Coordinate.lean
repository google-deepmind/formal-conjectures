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
import FormalConjectures.Wikipedia.RiemannZetaValues

/-! Scalar restriction for the first odd zeta coordinate, conditional on independence. -/

namespace Batch104

theorem atThree (z : Option ℕ → ℂ)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) z)
    (hz : z (some 0) = riemannZeta 3) : Transcendental ℚ (riemannZeta 3) := by
  rw [← hz]
  exact (hi.transcendental (some 0)).restrictScalars
    (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

#print axioms atThree
end Batch104
