import FormalConjectures.Wikipedia.RiemannZetaValues

/-! Scalar restriction for the first odd zeta coordinate, conditional on independence. -/

namespace Batch104

theorem atThree (z : Option ℕ → ℂ)
    (hi : AlgebraicIndependent (algebraicClosure ℚ ℂ) z)
    (hz : z (some 0) = riemannZeta 3) : Transcendental ℚ (riemannZeta 3) := by
  rw [← hz]
  exact (hi.transcendental (some 0)).restrictScalars
    (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective

#print axioms atThree
end Batch104
