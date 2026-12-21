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
import FormalConjectures.Wikipedia.SparseRuler

/-! Quadratic envelope for both orientations of Wichmann's construction. -/

namespace Batch111
open SparseRuler

theorem envelope (r s : ℕ) :
    3 * ((wichmannGaps r s).sum : ℤ) + 2 + (2 * (r : ℤ) + 1 - s)^2 =
      ((wichmannGaps r s).length + 1 : ℤ) * ((wichmannGaps r s).length + 2 : ℤ) := by
  rw [wichmannGaps_length, wichmannGaps_sum]
  push_cast
  ring

theorem excludes (g : List ℕ)
    (h : ((g.length : ℤ) + 1) * (g.length + 2 : ℤ) < 3 * (g.sum : ℤ) + 2) :
    ¬ ∃ r s, g = wichmannGaps r s ∨ g = (wichmannGaps r s).reverse := by
  rintro ⟨r,s,hg | hg⟩
  · rw [hg] at h
    linarith [envelope r s, sq_nonneg (2 * (r : ℤ) + 1 - s)]
  · rw [hg, List.length_reverse, List.sum_reverse] at h
    linarith [envelope r s, sq_nonneg (2 * (r : ℤ) + 1 - s)]

#print axioms envelope
#print axioms excludes
end Batch111
