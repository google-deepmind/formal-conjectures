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
import FormalConjectures.Wikipedia.LanderParkinAndSelfridgeConjecture

/-! The general bound implies the three-summand obstruction. -/

namespace Batch085

theorem five_three_of_general
    (h : ∀ (k n m : ℕ) (x : Fin n → ℕ) (y : Fin m → ℕ),
      0 < n → 0 < m →
      (∀ i, 0 < x i) → (∀ j, 0 < y j) →
      (∀ i j, x i ≠ y j) →
      ∑ i, x i ^ k = ∑ j, y j ^ k →
      k ≤ n + m) :
    ∀ x₁ x₂ x₃ y : ℕ,
      0 < x₁ → 0 < x₂ → 0 < x₃ → 0 < y →
      x₁ ^ 5 + x₂ ^ 5 + x₃ ^ 5 ≠ y ^ 5 := by
  intro x₁ x₂ x₃ y h₁ h₂ h₃ hy heq
  have p₁ : 0 < x₁ ^ 5 := by positivity
  have p₂ : 0 < x₂ ^ 5 := by positivity
  have p₃ : 0 < x₃ ^ 5 := by positivity
  have ne₁ : x₁ ≠ y := by intro e; rw [e] at heq; omega
  have ne₂ : x₂ ≠ y := by intro e; rw [e] at heq; omega
  have ne₃ : x₃ ≠ y := by intro e; rw [e] at heq; omega
  have bad := h 5 3 1 ![x₁, x₂, x₃] ![y] (by decide) (by decide)
    (by intro i; fin_cases i <;> first | exact h₁ | exact h₂ | exact h₃)
    (by intro j; fin_cases j; exact hy)
    (by intro i j; fin_cases j; fin_cases i <;> first | exact ne₁ | exact ne₂ | exact ne₃)
    (by simpa [Fin.sum_univ_succ, Nat.add_assoc] using heq)
  omega

#print axioms five_three_of_general

end Batch085
