import FormalConjectures.Wikipedia.JugglerConjecture

/-! Reduce the target to positive descent from odd starting points. -/

namespace Batch084

open JugglerConjecture

theorem even_drop (n : ℕ) (hn : 1 < n) (he : Even n) :
    0 < jugglerStep n ∧ jugglerStep n < n := by
  simp only [jugglerStep, he, ↓reduceIte, ← Real.sqrt_eq_rpow]
  have hr : (1 : ℝ) < n := by exact_mod_cast hn
  have hp : (0 : ℝ) < n := by linarith
  constructor
  · have h : (1 : ℝ) ≤ Real.sqrt n := by
      simpa using Real.sqrt_le_sqrt hr.le
    exact Nat.le_floor (by simpa using h)
  · apply (Nat.floor_lt (Real.sqrt_nonneg _)).mpr
    apply (Real.sqrt_lt hp.le hp.le).mpr
    nlinarith

theorem odd_descent_iff :
    (∀ n : ℕ, 0 < n → ∃ m : ℕ, jugglerStep^[m] n = 1) ↔
    (∀ n : ℕ, 1 < n → Odd n → ∃ m : ℕ,
      0 < jugglerStep^[m] n ∧ jugglerStep^[m] n < n) := by
  constructor
  · intro h n hn _
    obtain ⟨m, hm⟩ := h n (by omega)
    exact ⟨m, by rw [hm]; omega⟩
  · intro h n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro hn
      by_cases h1 : n = 1
      · exact ⟨0, h1⟩
      have hgt : 1 < n := by omega
      obtain ⟨m, hm, hl⟩ : ∃ m : ℕ, 0 < jugglerStep^[m] n ∧ jugglerStep^[m] n < n := by
        rcases Nat.even_or_odd n with he | ho
        · exact ⟨1, even_drop n hgt he⟩
        · exact h n hgt ho
      obtain ⟨k, hk⟩ := ih _ hl hm
      exact ⟨k + m, by rw [Function.iterate_add_apply]; exact hk⟩

#print axioms even_drop
#print axioms odd_descent_iff

end Batch084
