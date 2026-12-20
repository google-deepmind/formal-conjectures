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
