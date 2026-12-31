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

public import FormalConjecturesUtil

/-!
# Binary cyclic single-insertion covers

How short can a cyclic binary word be if every nine-bit target can be obtained
by inserting one bit into one of its eight-bit windows?

* P. Gaur, [Small cyclic single-insertion covering words](https://github.com/pragyaangaur/discrete-geometry/blob/4fc15530659a60351f58b1e7438c2b6cc1f1a74f/finite-geometry/manuscripts/cyclic-insertion-covers/paper.pdf),
  §1, Theorem 1 and the larger lengths left open in §2.
* [Problem F39](https://github.com/pragyaangaur/discrete-geometry/blob/4fc15530659a60351f58b1e7438c2b6cc1f1a74f/QUESTIONS.md#f39).
-/

@[expose] public section

namespace CyclicInsertionCovers

/-- Deleting one position from the target leaves a cyclic window of the word.
The starting position and the deleted position may depend on the target. -/
def Covers (n : ℕ) {p : ℕ} (w : Fin p → Fin 2) : Prop :=
  ∀ y : Fin (n + 1) → Fin 2, ∃ (a : Fin p) (d : Fin (n + 1)), ∀ i : Fin n,
    w ⟨(a.val + i.val) % p, Nat.mod_lt _ (Fin.pos a)⟩ = y (d.succAbove i)

/-- Each constant target forces a constant window of the same symbol. -/
@[category API, AMS 5 94]
theorem constant_window {n p : ℕ} {w : Fin p → Fin 2} (h : Covers n w) (b : Fin 2) :
    ∃ a : Fin p, ∀ i : Fin n, w ⟨(a.val + i.val) % p, Nat.mod_lt _ (Fin.pos a)⟩ = b := by
  obtain ⟨a, _, ha⟩ := h (fun _ => b)
  exact ⟨a, ha⟩

/-- For three-bit windows the shortest period is six, attained by $000111$. -/
@[category test, AMS 5 94]
theorem minimum_three : IsLeast {p : ℕ | ∃ w : Fin p → Fin 2, Covers 3 w} 6 := by
  constructor
  · refine ⟨![0,0,0,1,1,1], ?_⟩
    unfold Covers
    decide +kernel
  · rintro p ⟨w, hw⟩
    by_contra! hp
    interval_cases p <;> revert w <;> unfold Covers <;> decide +kernel

/-- The length-28 word of Theorem 1 covers every seven-bit target. -/
@[category test, AMS 5 94]
theorem cover_six : ∃ w : Fin 28 → Fin 2, Covers 6 w := by
  refine ⟨![0,0,0,0,0,0,1,0,1,0,1,1,0,1,0,0,0,0,1,1,1,1,1,1,0,0,1,1], ?_⟩
  unfold Covers
  decide +kernel

/-- The minimum period for binary windows of length eight. -/
def length_eight.answer : ℕ := by sorry

/-- Determine $L_2(8)$, the shortest length of a cyclic binary word whose
eight-bit windows cover every nine-bit target by one insertion. -/
@[category research open, question value, AMS 5 94]
theorem length_eight :
    IsLeast {p : ℕ | ∃ w : Fin p → Fin 2, Covers 8 w} length_eight.answer := by
  sorry

end CyclicInsertionCovers
