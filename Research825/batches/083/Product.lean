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
import FormalConjectures.Wikipedia.Irrational

/-! A conditional implication between two questions about e and π. -/

namespace Batch083

open Real MvPolynomial

theorem irrational_product {a b : ℝ} (h : AlgebraicIndependent ℚ ![a, b]) :
    Irrational (a * b) := by
  rintro ⟨q, hq⟩
  have he : aeval ![a, b] (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = aeval ![a, b] (C q) := by
    simpa using hq.symm
  have hp : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = C q :=
    (algebraicIndependent_iff_injective_aeval.mp h) he
  have hz := congrArg (eval (fun _ : Fin 2 => (0 : ℚ))) hp
  have ho := congrArg (eval (fun _ : Fin 2 => (1 : ℚ))) hp
  simp at hz ho
  linarith

theorem irrational_e_times_pi_of_independence
    (h : AlgebraicIndependent ℚ ![exp 1, π]) : Irrational (exp 1 * π) :=
  irrational_product h

#print axioms irrational_product
#print axioms irrational_e_times_pi_of_independence

end Batch083
