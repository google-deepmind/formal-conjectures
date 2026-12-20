import FormalConjectures.Wikipedia.SierpinskiEgyptianFractionConjecture

/-! A divisor-pair certificate for the remaining Sierpiński cases. -/

namespace Batch108
open SierpinskiEgyptianFractionConjecture

theorem split (n x a b k t r : ℕ) (hn : 0 < n) (hx : 0 < x)
    (ha : 0 < a) (hb : 0 < b) (hk : 0 < k) (ht : 0 < t)
    (hr : 5 * x = n + r) (hp : n * x = a * b * k) (hs : r * t = a + b) :
    HasSierpinskiDecomposition n := by
  refine ⟨x, b * k * t, a * k * t, hx, Nat.mul_pos (Nat.mul_pos hb hk) ht,
    Nat.mul_pos (Nat.mul_pos ha hk) ht, ?_⟩
  have hr' : 5 * (x : ℚ) = n + r := by exact_mod_cast hr
  have hp' : (n : ℚ) * x = a * b * k := by exact_mod_cast hp
  have hs' : (r : ℚ) * t = a + b := by exact_mod_cast hs
  push_cast
  rw [add_assoc]
  calc
    (5 : ℚ) / n = 1 / x + r / ((n : ℚ) * x) := by
      field_simp
      linear_combination hr'
    _ = _ := by
      rw [hp']
      congr 1
      field_simp
      linear_combination hs'

#print axioms split
end Batch108
