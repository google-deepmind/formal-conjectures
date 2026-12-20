import FormalConjectures.Wikipedia.MarkovNumbers

/-! Any two different sorted solutions at a fixed maximum are incomparable. -/

namespace Batch091

open MarkovNumbers

private theorem crossing {a b x y c : ℕ} (h : IsMarkovTriple a b c)
    (k : IsMarkovTriple x y c) (ha : a ≤ x) (hb : b ≤ y) (hne : a < x ∨ b < y) : False := by
  obtain ⟨pa, ab, bc, e⟩ := h
  obtain ⟨_, xy, yc, f⟩ := k
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_le ha
  obtain ⟨j, rfl⟩ := Nat.exists_eq_add_of_le hb
  have hc : 0 < c := by omega
  have u : 2 * a + i + c ≤ 3 * (b * c) := by
    have m := Nat.mul_le_mul_right c (show 1 ≤ b by omega)
    omega
  have v : 2 * b + j + c ≤ 3 * ((a + i) * c) := by
    have m := Nat.mul_le_mul_right c (show 1 ≤ a + i by omega)
    omega
  have pos := Nat.mul_pos (show 0 < i + j by omega) hc
  linarith only [e, f, Nat.mul_le_mul_right i u, Nat.mul_le_mul_right j v, pos]

theorem incomparable {a b x y c : ℕ} (h : IsMarkovTriple a b c)
    (k : IsMarkovTriple x y c) :
    (a = x ∧ b = y) ∨ (a < x ∧ y < b) ∨ (x < a ∧ b < y) := by
  have p := crossing h k
  have q := crossing k h
  by_cases ha : a ≤ x
  · by_cases hb : b ≤ y
    · have r := p ha hb
      exact Or.inl ⟨le_antisymm ha (le_of_not_gt (fun hlt => r (.inl hlt))),
        le_antisymm hb (le_of_not_gt (fun hlt => r (.inr hlt)))⟩
    · by_cases hx : x ≤ a
      · exact (q hx (by omega) (by omega)).elim
      · omega
  · by_cases hy : y ≤ b
    · exact (q (by omega) hy (by omega)).elim
    · omega

#print axioms incomparable

end Batch091
