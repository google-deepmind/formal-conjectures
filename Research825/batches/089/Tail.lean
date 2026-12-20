import FormalConjectures.Wikipedia.LychrelNumbers

/-! Exact tail reduction with the initial palindrome check retained. -/

namespace Batch089

open LychrelNumbers

theorem tail_iff (n : ℕ) :
    IsLychrel10 n ↔ ¬ IsPalindrome10 n ∧ IsLychrel10 (lychrelStep n) := by
  constructor
  · intro h
    exact ⟨h 0, fun k => h (k + 1)⟩
  · rintro ⟨h, ht⟩ (_ | k)
    · exact h
    · exact ht k

theorem collision (m n : ℕ) (hm : ¬ IsPalindrome10 m) (hn : ¬ IsPalindrome10 n)
    (e : lychrelStep m = lychrelStep n) : IsLychrel10 m ↔ IsLychrel10 n := by
  rw [tail_iff m, tail_iff n, e]
  exact and_congr (iff_of_true hm hn) Iff.rfl

theorem seed : IsLychrel10 196 ↔ IsLychrel10 295 := by
  apply collision
  · unfold IsPalindrome10
    decide
  · unfold IsPalindrome10
    decide
  · decide

#print axioms tail_iff
#print axioms collision
#print axioms seed

end Batch089
