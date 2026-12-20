import FormalConjectures.Wikipedia.Irrational

/-! A conditional implication between two questions about e and π. -/

namespace Batch083

open Real MvPolynomial

theorem irrational_product {a b : ℝ} (h : AlgebraicIndependent ℚ ![a, b]) :
    Irrational (a * b) := by
  rintro ⟨q, hq⟩
  have he : aeval ![a, b] (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = aeval ![a, b] (C q) := by
    simpa using hq.symm
  have hp : (X 0 * X 1 : MvPolynomial (Fin 2) ℚ) = C q :=
    (algebraicIndependent_iff_injective_aeval.mp h) he
  have hz := congrArg (eval (fun _ : Fin 2 => (0 : ℚ))) hp
  have ho := congrArg (eval (fun _ : Fin 2 => (1 : ℚ))) hp
  simp at hz ho
  linarith

theorem irrational_e_times_pi_of_independence
    (h : AlgebraicIndependent ℚ ![exp 1, π]) : Irrational (exp 1 * π) :=
  irrational_product h

#print axioms irrational_product
#print axioms irrational_e_times_pi_of_independence

end Batch083
