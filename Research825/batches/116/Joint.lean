import FormalConjectures.Wikipedia.Transcendental

/-! Conditional consequences of the joint independence argument in batch 116. -/

namespace Batch116

open Real

theorem powers
    (h : AlgebraicIndependent ℚ
      (![exp 1, π, log π, exp (π ^ 2), exp (exp 1), exp (log π * exp 1),
          exp (log π * √2), exp (log π * π)] : Fin 8 → ℝ)) :
    Transcendental ℚ (exp (π ^ 2)) ∧ Transcendental ℚ (exp (exp 1)) ∧
    Transcendental ℚ (π ^ exp 1) ∧ Transcendental ℚ (π ^ √2) ∧
    Transcendental ℚ (π ^ π) := by
  simp only [Real.rpow_def_of_pos Real.pi_pos]
  exact ⟨h.transcendental 3, h.transcendental 4, h.transcendental 5,
    h.transcendental 6, h.transcendental 7⟩

theorem power_injective (a b : ℝ) (h : π ^ a = π ^ b) : a = b := by
  rw [Real.rpow_def_of_pos Real.pi_pos, Real.rpow_def_of_pos Real.pi_pos,
    Real.exp_injective.eq_iff] at h
  exact mul_left_cancel₀ (Real.log_pos (by linarith [Real.pi_gt_three] : 1 < π)).ne' h

#print axioms powers
#print axioms power_injective

end Batch116
