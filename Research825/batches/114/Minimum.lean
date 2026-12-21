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
import FormalConjectures.Wikipedia.Taxicab

/-! Passing from candidate multisets to genuine minima for taxicab problems. -/

namespace Batch114

open Taxicab

theorem minimum_iff (k m n : ℕ) :
    (∃ x : ℕ, IsTaxicabFor k m n x) ↔ ∃ x : ℕ, IsTaxicabFor' k m n x := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx.1⟩
  · intro h
    exact ⟨Nat.find h, Nat.find_spec h, fun _ hy => Nat.find_min' h hy⟩

theorem lower_multiplicity {k m n r : ℕ} (hr : r ≤ n)
    (h : ∃ x : ℕ, IsTaxicabFor k m n x) :
    ∃ y : ℕ, IsTaxicabFor k m r y := by
  obtain ⟨x, S, hS, hsum⟩ := (minimum_iff k m n).mp h
  exact (minimum_iff k m r).mpr ⟨x, S, hr.trans hS, hsum⟩

theorem fifth_equivalence :
    (∃ n : ℕ, n ≥ 2 ∧ (∃ x : ℕ, IsTaxicabFor 5 2 n x)) ↔
      ∃ x : ℕ, IsTaxicabFor 5 2 2 x := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact lower_multiplicity hn h
  · exact fun h => ⟨2, le_rfl, h⟩

#print axioms minimum_iff
#print axioms lower_multiplicity
#print axioms fifth_equivalence

end Batch114
