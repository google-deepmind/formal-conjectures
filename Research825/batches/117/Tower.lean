import FormalConjectures.Wikipedia.Transcendental
import PiTower

/-! Conditional real projections from Kuberwastaken/pitower at 03856a37. -/

namespace Batch117

open Real

theorem tower_targets
    (h : ∀ (n : ℕ) (z : Fin n → ℂ), LinearIndependent ℚ z →
      n ≤ Algebra.trdeg ℚ
        (IntermediateField.adjoin ℚ (Set.range z ∪ Set.range (Complex.exp ∘ z)))) :
    Transcendental ℚ (π ^ (π ^ π)) ∧
    Transcendental ℚ (π ^ (π ^ (π ^ π))) ∧
    (¬ ∃ (n : ℤ), π ^ π ^ π ^ π = n) ∧ Transcendental ℚ (log π) := by
  have ha := PiTower.algebraicIndependent_five h
  refine ⟨ha.transcendental 3, ha.transcendental 4, ?_, ha.transcendental 0⟩
  rintro ⟨n, hn⟩
  exact PiTower.pi_pow_pi_pow_pi_pow_pi_ne_int h n hn

#print axioms PiTower.algebraicIndependent_five
#print axioms PiTower.pi_pow_pi_pow_pi_pow_pi_ne_int
#print axioms tower_targets

end Batch117
