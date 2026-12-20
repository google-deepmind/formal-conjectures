import FormalConjectures.Wikipedia.SumOfThreeCubes

/-! Partial results for the integer three-cube problem. -/

namespace Batch113

open SumOfThreeCubes

theorem scale (n a : ℤ) (h : IsSumOfThreeCubes n) :
    IsSumOfThreeCubes (a ^ 3 * n) := by
  obtain ⟨x, y, z, rfl⟩ := h
  exact ⟨a * x, a * y, a * z, by ring⟩

theorem family (t : ℤ) :
    IsSumOfThreeCubes (t ^ 3 + 6 * t) :=
  ⟨t + 1, t - 1, -t, by ring⟩

theorem unbounded_two (B : ℤ) :
    ∃ x y z : ℤ, B < x ∧ 2 = x ^ 3 + y ^ 3 + z ^ 3 := by
  let t := |B| + 1
  refine ⟨1 + 6 * t ^ 3, 1 - 6 * t ^ 3, -6 * t ^ 2, ?_, by ring⟩
  have ht : 1 ≤ t := by unfold t; have := abs_nonneg B; omega
  have hb : B < t := by unfold t; have := le_abs_self B; omega
  nlinarith [mul_nonneg (show 0 ≤ t by omega) (show 0 ≤ t ^ 2 - 1 by nlinarith)]

#print axioms scale
#print axioms family
#print axioms unbounded_two

end Batch113
