/-
Copyright 2026 The Formal Conjectures Authors.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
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
