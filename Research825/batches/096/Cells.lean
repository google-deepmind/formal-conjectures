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
import FormalConjectures.Wikipedia.Oppermann

/-! A reindexing of the two strict intervals. No use of the conjectures. -/

namespace Batch096
open Finset

def boundary (k : ℕ) := (k / 2) * ((k + 1) / 2)
def Hit (k : ℕ) : Prop := ∃ p ∈ Ioo (boundary k) (boundary (k + 1)), p.Prime

theorem even_edge (x : ℕ) : boundary (2 * x) = x ^ 2 := by
  unfold boundary
  rw [show 2 * x / 2 = x by omega, show (2 * x + 1) / 2 = x by omega, pow_two]

theorem odd_edge (x : ℕ) : boundary (2 * x + 1) = x * (x + 1) := by
  unfold boundary
  rw [show (2 * x + 1) / 2 = x by omega, show (2 * x + 1 + 1) / 2 = x + 1 by omega]

theorem left_cell (x : ℕ) (hx : 2 ≤ x) :
    Hit (2 * x - 1) ↔ ∃ p ∈ Ioo (x * (x - 1)) (x ^ 2), p.Prime := by
  have h : boundary (2 * x - 1) = x * (x - 1) := by
    rw [show 2 * x - 1 = 2 * (x - 1) + 1 by omega, odd_edge,
      show x - 1 + 1 = x by omega, mul_comm]
  unfold Hit
  rw [h, show 2 * x - 1 + 1 = 2 * x by omega, even_edge]

theorem right_cell (x : ℕ) :
    Hit (2 * x) ↔ ∃ p ∈ Ioo (x ^ 2) (x * (x + 1)), p.Prime := by
  unfold Hit
  rw [even_edge, odd_edge]

theorem cells_iff : (∀ k ≥ 3, Hit k) ↔ ∀ x : ℕ, 2 ≤ x →
    (∃ p ∈ Ioo (x * (x - 1)) (x ^ 2), p.Prime) ∧
    (∃ p ∈ Ioo (x ^ 2) (x * (x + 1)), p.Prime) := by
  constructor
  · intro h x hx
    exact ⟨(left_cell x hx).mp (h _ (by omega)), (right_cell x).mp (h _ (by omega))⟩
  · intro h k hk
    by_cases e : k % 2 = 0
    · have a := (right_cell (k / 2)).mpr (h (k / 2) (by omega)).2
      rwa [show 2 * (k / 2) = k by omega] at a
    · have a := (left_cell ((k + 1) / 2) (by omega)).mpr (h ((k + 1) / 2) (by omega)).1
      rwa [show 2 * ((k + 1) / 2) - 1 = k by omega] at a

#print axioms even_edge
#print axioms odd_edge
#print axioms left_cell
#print axioms right_cell
#print axioms cells_iff
end Batch096
