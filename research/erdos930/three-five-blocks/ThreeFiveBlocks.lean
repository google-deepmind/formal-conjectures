import Mathlib

/-!
# Minimal five-block square products

Svyable research, 2026-12-08. AI-assisted proof draft.
This standalone module does not import the open Erdős conjectures.
-/

namespace ThreeFiveBlocks

def block (a : ℕ) : ℕ := a * (a + 1) * (a + 2) * (a + 3) * (a + 4)

def product (a b c : ℕ) : ℕ := block a * block b * block c

theorem first_witness : (1247500800 : ℕ) ^ 2 = product 4 13 48 := by
  decide

theorem second_witness : (1871251200 : ℕ) ^ 2 = product 5 13 48 := by
  decide

-- Split the first finite index to keep each decision proof small.
set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem finite_classification (a : Fin 49) :
    ∀ b c : Fin 49, 1 ≤ a.val → a.val + 5 ≤ b.val →
      b.val + 5 ≤ c.val →
      (Nat.sqrt (product a.val b.val c.val)) ^ 2 = product a.val b.val c.val →
      (a.val = 4 ∨ a.val = 5) ∧ b.val = 13 ∧ c.val = 48 := by
  fin_cases a <;> decide

/-- Among three positive disjoint five-element blocks ending at most at 52,
exactly two ordered triples of starts have square product. -/
theorem classify (a b c : ℕ) (ha : 1 ≤ a) (hab : a + 5 ≤ b)
    (hbc : b + 5 ≤ c) (hc : c + 4 ≤ 52) :
    (∃ x : ℕ, x ^ 2 = product a b c) ↔
      (a = 4 ∨ a = 5) ∧ b = 13 ∧ c = 48 := by
  constructor
  · rintro ⟨x, hx⟩
    have hs : (Nat.sqrt (product a b c)) ^ 2 = product a b c := by
      rw [← hx, Nat.sqrt_eq']
    exact finite_classification ⟨a, by omega⟩ ⟨b, by omega⟩
      ⟨c, by omega⟩ ha hab hbc hs
  · rintro ⟨ha', rfl, rfl⟩
    rcases ha' with rfl | rfl
    · exact ⟨1247500800, first_witness⟩
    · exact ⟨1871251200, second_witness⟩

/-- The largest endpoint of any positive ordered disjoint three-block square
product is at least 52, and the first witness attains this bound. -/
theorem endpoint_lower_bound (a b c x : ℕ) (ha : 1 ≤ a)
    (hab : a + 5 ≤ b) (hbc : b + 5 ≤ c)
    (hx : x ^ 2 = product a b c) : 52 ≤ c + 4 := by
  by_contra h
  have hle : c + 4 ≤ 52 := by omega
  obtain ⟨_, _, hc⟩ := (classify a b c ha hab hbc hle).mp ⟨x, hx⟩
  omega

#print axioms first_witness
#print axioms second_witness
#print axioms classify
#print axioms endpoint_lower_bound

end ThreeFiveBlocks
