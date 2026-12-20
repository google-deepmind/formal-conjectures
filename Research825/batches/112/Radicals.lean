import FormalConjectures.Wikipedia.SquareRootSum

/-! Exact changes of inputs for the two square-root comparison predicates. -/

namespace Batch112
open PolyTime

theorem single (l : List ℕ) (t : ℕ) :
    squareRootSum l t = squareRootSumTwoSided l [t ^ 2] := by
  simp [squareRootSum, squareRootSumTwoSided, Real.sqrt_sq (Nat.cast_nonneg t)]

theorem padding (l r : List ℕ) :
    squareRootSumTwoSided (4 :: l) (1 :: 1 :: r) = squareRootSumTwoSided l r := by
  have h : Real.sqrt 4 = 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
  have e (x : ℝ) : 1 + (1 + x) = 2 + x := by ring
  simp [squareRootSumTwoSided, h, e]

#print axioms single
#print axioms padding
end Batch112
