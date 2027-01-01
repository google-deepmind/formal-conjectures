/-
Copyright 2027 The Formal Conjectures Authors.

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
# Binary single-insertion covering codes

* P. Gaur, [Kernel-checked small binary single-insertion covering codes](https://github.com/pragyaangaur/discrete-geometry/blob/4fc15530659a60351f58b1e7438c2b6cc1f1a74f/finite-geometry/manuscripts/insertion-covering/paper.pdf),
  Theorem 1 and [Question F38](https://github.com/pragyaangaur/discrete-geometry/blob/4fc15530659a60351f58b1e7438c2b6cc1f1a74f/QUESTIONS.md#f38).
-/

@[expose] public section

namespace BinaryInsertionCovers

/-- Delete bit $i$, preserving the lower bits and shifting higher bits down by one. -/
def deleteBit (t i : ℕ) : ℕ :=
  t % 2 ^ i + t / 2 ^ (i + 1) * 2 ^ i

/-- Words are binary numerals padded with leading zeros to the specified width.
Every nine-bit target must yield a codeword after deleting one of its nine bits. -/
def Covers (C : Finset ℕ) : Prop :=
  (∀ w ∈ C, w < 256) ∧ ∀ t : Fin 512, ∃ i : Fin 9, deleteBit t.val i.val ∈ C

/-- The length-eight construction in Theorem 1. -/
private def code8 : Finset ℕ :=
  {0, 3, 6, 9, 12, 15, 18, 24, 27, 29, 30, 33, 36, 39, 48, 51, 54, 57, 60, 63, 66, 71,
   72, 85, 90, 96, 99, 102, 105, 108, 111, 113, 120, 123, 126, 128, 129, 135, 138,
   147, 150, 153, 156, 159, 162, 165, 168, 174, 183, 186, 189, 192, 195, 198, 201,
   204, 207, 216, 219, 225, 228, 231, 234, 237, 240, 243, 249, 252, 254, 255}

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Theorem 1 gives a cover of all 512 targets using 70 words. -/
@[category test, AMS 5 94]
theorem seventy_suffice : ∃ C : Finset ℕ, Covers C ∧ C.card = 70 := by
  refine ⟨code8, ?_, by decide⟩
  unfold Covers
  decide +kernel

/-- The minimum size of a binary single-insertion cover at length eight. -/
def length_eight.answer : ℕ := by sorry

/-- Determine $K(8)$. Question F38 asks whether a cover of size at most 69 exists. -/
@[category research open, question value, AMS 5 94]
theorem length_eight :
    IsLeast {m : ℕ | ∃ C : Finset ℕ, Covers C ∧ C.card = m}
      length_eight.answer := by
  sorry

end BinaryInsertionCovers
