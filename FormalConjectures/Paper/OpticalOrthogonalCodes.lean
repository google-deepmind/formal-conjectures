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
# Doubling the length of weight-five optical orthogonal codes

* P. Gaur, [Formal optimality of five weight-five optical orthogonal codes](https://github.com/pragyaangaur/discrete-geometry/blob/880a810ea98c2edc46dd972b3644f54c6f59d9c5/finite-geometry/manuscripts/optical-orthogonal-codes/paper.pdf),
  Theorems 1 and 2 and [Question F32](https://github.com/pragyaangaur/discrete-geometry/blob/880a810ea98c2edc46dd972b3644f54c6f59d9c5/QUESTIONS.md#f32).
-/

@[expose] public section

namespace OpticalOrthogonalCodes

/-- All nonzero directed differences arising within blocks. -/
def differences {v : ℕ} (C : Finset (Finset (ZMod v))) : Finset (ZMod v) :=
  C.biUnion fun B => B.offDiag.image fun p => p.1 - p.2

/-- Each five-element block contributes twenty ordered pairs of distinct points.
Having twenty distinct differences per block in the union rules out all collisions,
including those between blocks. This is the correlation-one criterion of Theorem 1. -/
def IsCode {v : ℕ} (C : Finset (Finset (ZMod v))) : Prop :=
  (∀ B ∈ C, B.card = 5) ∧ (differences C).card = 20 * C.card

/-- Theorem 1. All directed differences must fit in the nonzero residues. -/
@[category API, AMS 5 94]
theorem packing_bound {v : ℕ} [NeZero v] {C : Finset (Finset (ZMod v))} (h : IsCode C) :
    C.card ≤ (v - 1) / 20 := by
  have sub : differences C ⊆ Finset.univ.erase 0 := by
    intro d hd
    obtain ⟨B, _, hB⟩ := Finset.mem_biUnion.mp hd
    obtain ⟨⟨x, y⟩, hxy, rfl⟩ := Finset.mem_image.mp hB
    exact Finset.mem_erase.mpr ⟨sub_ne_zero.mpr (Finset.mem_offDiag.mp hxy).2.2,
      Finset.mem_univ _⟩
  have bound := Finset.card_le_card sub
  rw [h.2, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, ZMod.card] at bound
  omega

/-- A positive length admits a code meeting the packing bound. -/
def Attains (v : ℕ) : Prop :=
  0 < v ∧ ∃ C : Finset (Finset (ZMod v)), IsCode C ∧ C.card = (v - 1) / 20

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
/-- Theorem 2. The five families in Table 1 attain the bound. -/
@[category test, AMS 5 94]
theorem five_lengths :
    Attains 143 ∧ Attains 144 ∧ Attains 146 ∧ Attains 162 ∧ Attains 167 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨by decide,
      {{0, 22, 36, 55, 84}, {0, 8, 11, 49, 58}, {0, 4, 25, 67, 90},
       {0, 6, 13, 37, 52}, {0, 1, 17, 83, 109}, {0, 2, 12, 56, 125},
       {0, 5, 32, 75, 103}}, ⟨?_, by decide⟩, by decide⟩
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨by decide,
      {{0, 16, 21, 35, 41}, {0, 49, 99, 102, 136}, {0, 7, 9, 33, 69},
       {0, 4, 31, 44, 83}, {0, 1, 30, 86, 97}, {0, 15, 38, 70, 116},
       {0, 10, 22, 73, 90}}, ⟨?_, by decide⟩, by decide⟩
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨by decide,
      {{0, 9, 40, 84, 139}, {0, 23, 27, 33, 143}, {0, 1, 81, 83, 134},
       {0, 17, 89, 94, 118}, {0, 78, 92, 103, 138}, {0, 42, 61, 76, 98},
       {0, 21, 39, 88, 126}}, ⟨?_, by decide⟩, by decide⟩
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨by decide,
      {{0, 2, 16, 109, 129}, {0, 3, 34, 43, 94}, {0, 4, 5, 29, 92},
       {0, 23, 96, 123, 140}, {0, 32, 78, 90, 108}, {0, 11, 48, 112, 154},
       {0, 41, 79, 126, 136}, {0, 7, 13, 28, 110}}, ⟨?_, by decide⟩, by decide⟩
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  · refine ⟨by decide,
      {{0, 29, 132, 134, 150}, {0, 73, 79, 118, 131}, {0, 59, 155, 156, 163},
       {0, 15, 34, 72, 82}, {0, 44, 87, 137, 164}, {0, 14, 37, 68, 92},
       {0, 5, 26, 66, 91}, {0, 9, 41, 69, 125}}, ⟨?_, by decide⟩, by decide⟩
    intro B hB
    simp only [Finset.mem_insert, Finset.mem_singleton] at hB
    rcases hB with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

/-- The lengths for which doubling preserves attainment of the packing bound. -/
def doubling.answer : Set ℕ := by sorry

/-- Question F32. Determine all positive lengths $v$ for which both $v$ and $2v$
admit weight-five correlation-one codes meeting their respective packing bounds. -/
@[category research open, question value, AMS 5 94]
theorem doubling : {v : ℕ | Attains v ∧ Attains (2 * v)} = doubling.answer := by
  sorry

end OpticalOrthogonalCodes
