import FormalConjectures.Wikipedia.EulerBrick

namespace Batch072

open EulerBrick

def HasBrick (n : ℕ) : Prop := ∃ s : Fin n → ℕ+, IsEulerHyperBrick n s

theorem restrictSides {m n : ℕ} (h : m ≤ n) (hn : HasBrick n) : HasBrick m := by
  obtain ⟨s, hs⟩ := hn
  let f : Fin m → Fin n := fun i => ⟨i.val, Nat.lt_of_lt_of_le i.isLt h⟩
  refine ⟨fun i => s (f i), ?_⟩
  intro i j hij
  have hd : f i ≠ f j := fun e => hij (Fin.ext (congrArg Fin.val e))
  exact hs hd

theorem unbounded_iff :
    (∀ n > 3, ∃ s : Fin n → ℕ+, IsEulerHyperBrick n s) ↔
    (∀ m : ℕ, ∃ n : ℕ, m ≤ n ∧ HasBrick n) := by
  constructor
  · intro h m
    exact ⟨m + 4, by omega, h (m + 4) (by omega)⟩
  · intro h m _
    obtain ⟨n, hmn, hn⟩ := h m
    exact restrictSides hmn hn

theorem four_required (h : ∀ n > 3, ∃ s : Fin n → ℕ+, IsEulerHyperBrick n s) :
    ∃ s : Fin 4 → ℕ+, IsEulerHyperBrick 4 s := h 4 (by decide)

#print axioms restrictSides
#print axioms unbounded_iff
#print axioms four_required
end Batch072
