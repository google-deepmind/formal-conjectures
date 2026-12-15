import Std

namespace Area

/-- Sidelengths a, 2b, 3c of the three strips in the area estimate.
D is the total overlap excess and E the corner correction. -/
theorem imbalance (a b c : Nat) (hab : 2*a ≤ 5*b) (hac : 2*a ≤ 5*c)
    (hba : 2*b ≤ 5*a) (hbc : 2*b ≤ 5*c) :
    3 * ((a - (2*b+3*c)) + (2*b - (a+3*c))) ≤ a + 2*b - 3*c := by
  omega

theorem loss (D E : Nat) (h : 3*E ≤ D) :
    8 * (D*D) ≤ 9 * (D*D - E*E) := by
  have t := Nat.mul_le_mul h h
  have he : 3*E*(3*E) = 9*(E*E) := by
    rw [Nat.mul_mul_mul_comm, show 3*3 = 9 from rfl]
  rw [he] at t
  omega

#print axioms imbalance
#print axioms loss
end Area
