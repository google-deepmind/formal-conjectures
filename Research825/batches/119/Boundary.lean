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
import FormalConjectures.Wikipedia.TwinPrimes
import FormalConjectures.Wikipedia.UnionClosed

/-! The exact alternative supplied by Chen and the parity consequence of attained tightness. -/

namespace Batch119

theorem chen_split
    (h : {p : ℕ | Prime p ∧ (Prime (p + 2) ∨ ∃ q r : ℕ, Prime q ∧ Prime r ∧
      p + 2 = q * r)}.Infinite) :
    {p : ℕ | Prime p ∧ Prime (p + 2)}.Infinite ∨
    {p : ℕ | Prime p ∧ ¬ Prime (p + 2) ∧ ∃ q r : ℕ, Prime q ∧ Prime r ∧
      p + 2 = q * r}.Infinite := by
  by_contra hneg
  have hfin := not_or.mp hneg
  simp only [Set.not_infinite] at hfin
  apply h
  apply (hfin.1.union hfin.2).subset
  rintro p ⟨hp, ht⟩
  by_cases hh : Prime (p + 2)
  · exact Or.inl ⟨hp, hh⟩
  · exact Or.inr ⟨hp, hh, ht.resolve_left hh⟩

open Finset

theorem tight_even {α : Type*} [DecidableEq α] (A : Finset (Finset α))
    (h : IsGreatest (Set.range fun i : α => (#{x ∈ A | i ∈ x} : ℚ)) ((1 / 2 : ℚ) * #A)) :
    Even #A := by
  obtain ⟨i, hi⟩ := h.1
  refine ⟨#{x ∈ A | i ∈ x}, ?_⟩
  change (#{x ∈ A | i ∈ x} : ℚ) = (1 / 2 : ℚ) * #A at hi
  have he : (#A : ℚ) = (#{x ∈ A | i ∈ x} : ℚ) + (#{x ∈ A | i ∈ x} : ℚ) := by
    linarith
  exact_mod_cast he

#print axioms chen_split
#print axioms tight_even
end Batch119
