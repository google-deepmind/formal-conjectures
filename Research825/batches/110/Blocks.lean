import FormalConjectures.Wikipedia.SkewesNumber

/-! Combining the three estimates in a block exclusion for the Skewes problem. -/

namespace Batch110

theorem block (x n : ℕ) (g a u : ℝ)
    (base : (Nat.primeCounting x : ℝ) + g ≤ Real.logIntegral (x : ℝ))
    (growth : Real.logIntegral (x : ℝ) + a ≤ Real.logIntegral (n : ℝ))
    (count : (Nat.primeCounting n : ℝ) ≤ (Nat.primeCounting x : ℝ) + u)
    (budget : u ≤ g + a) :
    (Nat.primeCounting n : ℝ) ≤ Real.logIntegral (n : ℝ) := by
  linarith

#print axioms block
end Batch110
