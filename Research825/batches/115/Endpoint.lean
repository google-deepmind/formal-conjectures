import FormalConjectures.Wikipedia.Transcendental

/-! Exact conditional transfer from the external sum-and-product challenge. -/

namespace Batch115

theorem endpoints
    (h : AlgebraicIndependent (algebraicClosure ℚ ℂ)
      ![↑(Real.exp 1 + Real.pi), (↑(Real.exp 1 * Real.pi) : ℂ)]) :
    Transcendental ℚ (Real.exp 1 + Real.pi) ∧
      Transcendental ℚ (Real.exp 1 * Real.pi) := by
  have ha : AlgebraicIndependent ℚ ![Real.exp 1 + Real.pi, Real.exp 1 * Real.pi] := by
    apply AlgebraicIndependent.of_comp (IsScalarTower.toAlgHom ℚ ℝ ℂ)
    convert h.restrictScalars (algebraMap ℚ (algebraicClosure ℚ ℂ)).injective using 1
    ext i
    fin_cases i <;> rfl
  exact ⟨ha.transcendental 0, ha.transcendental 1⟩

#print axioms endpoints

end Batch115
