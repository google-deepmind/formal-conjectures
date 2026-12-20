import FormalConjectures.Wikipedia.Taxicab

/-! Passing from candidate multisets to genuine minima for taxicab problems. -/

namespace Batch114

open Taxicab

theorem minimum_iff (k m n : ℕ) :
    (∃ x : ℕ, IsTaxicabFor k m n x) ↔ ∃ x : ℕ, IsTaxicabFor' k m n x := by
  classical
  constructor
  · rintro ⟨x, hx⟩
    exact ⟨x, hx.1⟩
  · intro h
    exact ⟨Nat.find h, Nat.find_spec h, fun _ hy => Nat.find_min' h hy⟩

theorem lower_multiplicity {k m n r : ℕ} (hr : r ≤ n)
    (h : ∃ x : ℕ, IsTaxicabFor k m n x) :
    ∃ y : ℕ, IsTaxicabFor k m r y := by
  obtain ⟨x, S, hS, hsum⟩ := (minimum_iff k m n).mp h
  exact (minimum_iff k m r).mpr ⟨x, S, hr.trans hS, hsum⟩

theorem fifth_equivalence :
    (∃ n : ℕ, n ≥ 2 ∧ (∃ x : ℕ, IsTaxicabFor 5 2 n x)) ↔
      ∃ x : ℕ, IsTaxicabFor 5 2 2 x := by
  constructor
  · rintro ⟨n, hn, h⟩
    exact lower_multiplicity hn h
  · exact fun h => ⟨2, le_rfl, h⟩

#print axioms minimum_iff
#print axioms lower_multiplicity
#print axioms fifth_equivalence

end Batch114
