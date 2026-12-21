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
import FormalConjectures.Wikipedia.Gilbreath

/-! The second column and a finite triangle certificate for Gilbreath. -/

namespace Batch077
open Gilbreath

theorem step (k : ℕ) (h : d k 0 = 1) :
    d (k+1) 0 = 1 ↔ d k 1 = 0 ∨ d k 1 = 2 := by
  have aux (a : ℕ) : Int.natAbs ((a : ℤ) - 1) = 1 ↔ a = 0 ∨ a = 2 := by
    constructor <;> intro ha <;> omega
  simp only [d, h]
  exact aux (d k 1)

theorem front :
    (∀ k : ℕ+, d k 0 = 1) ↔ ∀ k : ℕ, 0 < k → d k 1 = 0 ∨ d k 1 = 2 := by
  constructor
  · intro h k hk
    exact (step k (h ⟨k, hk⟩)).mp (h ⟨k+1, by omega⟩)
  · intro h k
    obtain ⟨n, hn⟩ := k
    change d n 0 = 1
    induction n with
    | zero => omega
    | succ n ih =>
      by_cases hz : n = 0
      · subst n
        simp [d, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three]
      · exact (step n (ih (by omega))).mpr (h n (by omega))

theorem cone (k w : ℕ) (h0 : d k 0 = 1)
    (h : ∀ i : ℕ, 0 < i → i ≤ w → d k i = 0 ∨ d k i = 2) :
    ∀ j ≤ w, d (k+j) 0 = 1 := by
  induction w generalizing k with
  | zero =>
    intro j hj
    have : j = 0 := by omega
    simpa [this] using h0
  | succ w ih =>
    have base := (step k h0).mpr (h 1 (by omega) (by omega))
    have nextRow : ∀ i : ℕ, 0 < i → i ≤ w → d (k+1) i = 0 ∨ d (k+1) i = 2 := by
      intro i hi hu
      have ha := h i hi (by omega)
      have hb := h (i+1) (by omega) (by omega)
      simp only [d]
      omega
    intro j hj
    cases j with
    | zero => exact h0
    | succ j =>
      rw [show k + (j+1) = k+1+j by omega]
      exact ih (k+1) base nextRow j (by omega)

#print axioms step
#print axioms front
#print axioms cone
end Batch077
