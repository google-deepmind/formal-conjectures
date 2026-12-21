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

/-! The algebraic implication used for entry 475.
The deep existence theorem giving the three inputs in a torsion-free group algebra
is external to this development. -/
namespace Idempotent475

theorem of_triple {R : Type u} [Mul R] [OfNat R 0] [OfNat R 1]
    (assoc : ∀ x y z : R, (x * y) * z = x * (y * z))
    (one_mul : ∀ x : R, 1 * x = x) (mul_one : ∀ x : R, x * 1 = x)
    (mul_zero : ∀ x : R, x * 0 = 0) (zero_mul : ∀ x : R, 0 * x = 0)
    (a b c : R) (hab : a * b = 1) (hac : a * c = 0) (hc : c ≠ 0) :
    ∃ e : R, e * e = e ∧ e ≠ 0 ∧ e ≠ 1 := by
  refine ⟨b * a, ?_, ?_, ?_⟩
  · rw [assoc b a, ← assoc a b, hab, one_mul]
  · intro h
    have ha : a = 0 := by
      calc
        a = 1 * a := (one_mul a).symm
        _ = (a*b)*a := by rw [hab]
        _ = a*(b*a) := assoc a b a
        _ = 0 := by rw [h, mul_zero]
    have h₀ : (1 : R) = 0 := by
      calc
        1 = a * b := hab.symm
        _ = 0 * b := by rw [ha]
        _ = 0 := zero_mul b
    exact hc (by rw [← mul_one c, h₀, mul_zero])
  · intro h
    exact hc (by rw [← one_mul c, ← h, assoc, hac, mul_zero])

#print axioms Idempotent475.of_triple
end Idempotent475
