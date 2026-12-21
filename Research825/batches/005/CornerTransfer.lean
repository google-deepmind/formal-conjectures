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

/- Arithmetic and translation steps for local row 026. -/
namespace CornerTransfer

/-- If the sum of the two second moments dominates twice the product of
the mass and a lower degree bound, discard all identity steps. -/
theorem density (n a h v c d : Nat)
    (horizontal : a * d ≤ h) (vertical : a * d ≤ v)
    (incidence : h + v ≤ c + a * (n + 1)) (e : Nat)
    (gap : n + 1 + e ≤ 2 * d) : a * e ≤ c := by
  have t := Nat.mul_le_mul_left a gap
  rw [Nat.mul_add, Nat.mul_left_comm, Nat.two_mul] at t
  omega

/-- The noncommuting base factors remain on the right. -/
theorem pullback {M G : Type} [Add M] [Mul G] (f : M → G)
    (add : ∀ a b, f (a + b) = f a * f b)
    (assoc : ∀ a b c : G, (a * b) * c = a * (b * c))
    (A : G → G → Prop) (x y : G) (i j d : M)
    (corner : A (f i * x) (f j * y) ∧ A (f (d + i) * x) (f j * y) ∧
      A (f i * x) (f (d + j) * y)) :
    A (f i * x) (f j * y) ∧ A (f d * (f i * x)) (f j * y) ∧
      A (f i * x) (f d * (f j * y)) := by
  simp only [add, assoc] at corner
  exact corner

/-- Counting conversion for a bounded model of side m. -/
theorem transfer (n m c a : Nat) (count : a ≤ m * m * m * (c + n * n))
    (room : 2 * (m * m * m * (n * n)) ≤ a) : a ≤ 2 * (m * m * m * c) := by
  rw [Nat.mul_add] at count
  omega

#print axioms density
#print axioms pullback
#print axioms transfer

end CornerTransfer
