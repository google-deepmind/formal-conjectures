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

/-! Conditional consequences of algebraic independence. Index zero denotes zeta at three. -/

namespace Batch103
open MvPolynomial

theorem coordinate (z : ℕ → ℝ) (hi : AlgebraicIndependent ℚ z) (m : ℕ) :
    Irrational (z m) := by
  rintro ⟨q, hq⟩
  have he : (X m : MvPolynomial ℕ ℚ) = C q := by
    apply (algebraicIndependent_iff_injective_aeval.mp hi)
    simpa using hq.symm
  have bad := congrArg (eval (fun _ : ℕ => q + 1)) he
  simp at bad

variable (z : ℕ → ℝ) (hi : AlgebraicIndependent ℚ z)
  (hz : ∀ m : ℕ, riemannZeta (2 * ((m + 1 : ℕ) : ℂ) + 1) = z m)

include hi hz

theorem odd (n : ℕ) (hn : 0 < n) :
    ∃ x, Irrational x ∧ riemannZeta (2 * n + 1) = x := by
  cases n with
  | zero => omega
  | succ m => exact ⟨z m, coordinate z hi m, hz m⟩

theorem seven : ∃ x, Irrational x ∧ riemannZeta 7 = x := by
  simpa only [show (2 : ℂ) * (↑(3 : ℕ)) + 1 = 7 by norm_num] using odd z hi hz 3 (by decide)

theorem nine : ∃ x, Irrational x ∧ riemannZeta 9 = x := by
  simpa only [show (2 : ℂ) * (↑(4 : ℕ)) + 1 = 9 by norm_num] using odd z hi hz 4 (by decide)

theorem eleven : ∃ x, Irrational x ∧ riemannZeta 11 = x := by
  simpa only [show (2 : ℂ) * (↑(5 : ℕ)) + 1 = 11 by norm_num] using odd z hi hz 5 (by decide)

#print axioms coordinate
#print axioms odd
#print axioms seven
#print axioms nine
#print axioms eleven
end Batch103
