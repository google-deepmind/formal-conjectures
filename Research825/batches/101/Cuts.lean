import Std

/-! Numerical implications of the separately checked Ramsey incidence bounds. -/
namespace Batch101
theorem circulant (deletions additions special : Nat)
    (h : 43 ≤ 3 * deletions + special) (j : 9 * special ≤ 22 * additions) :
    15 ≤ deletions + additions := by omega

theorem paley (red blue : Nat) (r : 8 ≤ red)
    (h : red ≤ 9 → blue ≤ 1 + 5) (k : blue ≤ 9 → red ≤ 1 + 5) :
    20 ≤ red + blue := by omega

#print axioms circulant
#print axioms paley
end Batch101
