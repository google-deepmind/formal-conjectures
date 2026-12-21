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

public import Mathlib.Algebra.Polynomial.RuleOfSigns

/-! # Supplemental lemmas for Descartes' rule of signs -/

@[expose] public section

namespace Polynomial

/-- A nonzero polynomial has at least `signVariations + 1` nonzero coefficients. -/
theorem signVariations_add_one_le_card_support {P : ℤ[X]} (hP : P ≠ 0) :
    P.signVariations + 1 ≤ P.support.card := by
  induction h : P.support.card generalizing P with
  | zero => simp_all
  | succ k ih =>
    by_cases hE : P.eraseLead = 0
    · have := eraseLead_add_monomial_natDegree_leadingCoeff P
      rw [hE, zero_add] at this
      rw [← this, signVariations_monomial]
      omega
    · have h1 := signVariations_le_eraseLead_succ P
      have h2 := ih hE (by rw [card_support_eraseLead, h]; rfl)
      omega

end Polynomial
