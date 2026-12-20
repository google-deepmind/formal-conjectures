import FormalConjectures.Wikipedia.Mandelbrot

/-! Quadratic fixed-point parameters, including the strict multiplier cutoff. -/

namespace Batch090

open Mandelbrot Function

theorem fixed_iff (z c : ℂ) :
    IsAttractingCycle (fun x : ℂ ↦ x ^ 2 + c) 1 z ↔ c = z - z ^ 2 ∧ ‖2 * z‖ < 1 := by
  have hd : HasDerivAt (fun x : ℂ ↦ x ^ 2 + c) (2 * z) z := by
    simpa using ((hasDerivAt_id' z).pow 2).add_const c
  simp only [IsAttractingCycle, IsPeriodicPt, IsFixedPt, iterate_one]
  constructor
  · rintro ⟨_, h, _, h'⟩
    rw [hd.deriv] at h'
    exact ⟨by linear_combination h, h'⟩
  · rintro ⟨h, h'⟩
    exact ⟨by decide, by linear_combination h, hd.differentiableAt, by rw [hd.deriv]; exact h'⟩

#print axioms fixed_iff

end Batch090
