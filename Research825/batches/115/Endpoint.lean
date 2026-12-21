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

/-! Exact conditional transfer from the external sum-and-product challenge. -/

namespace Batch115

theorem endpoints
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![↑(Real.exp 1 + Real.pi), (↑(Real.exp 1 * Real.pi) : ℂ)]) :
    Transcendental ℚ (Real.exp 1 + Real.pi) ∧
      Transcendental ℚ (Real.exp 1 * Real.pi) := by
  have ha : AlgebraicIndependent ℚ ![Real.exp 1 + Real.pi, Real.exp 1 * Real.pi] := by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    convert h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨ha.transcendental 0, ha.transcendental 1⟩

#print axioms endpoints

end Batch115
