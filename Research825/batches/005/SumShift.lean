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

/-! Discrete arithmetic in the Green 22 upper bound. -/
namespace SumShift

theorem identities (c s q u n : Nat) :
    c * n + (c * s) * q * s * u = c * (n + q * (s * s) * u) ∧
    (c * n) * ((c * s) * q * s * u) = (c * s) * (c * s) * q * u * n := by
  constructor
  · rw [Nat.mul_add]
    ac_rfl
  · ac_rfl

theorem divisorLift (a b U L R w z t : Nat)
    (hu : U = a * w) (hs : U = b * z)
    (hr : R = U * U * U * L * L * t) :
    R = b * (L * a) * (L * a) * (z * w * w * t) := by
  rw [hr]
  calc
    _ = (a * w) * (a * w) * (b * z) * L * L * t := by rw [← hu, ← hs]
    _ = _ := by ac_rfl

def exponent : Nat → Nat
  | 0 => 1
  | j + 1 => 3 + 2 * exponent j

theorem closed (j : Nat) : exponent j + 3 = 4 * 2 ^ j := by
  induction j with
  | zero => decide
  | succ j ih =>
    rw [exponent, Nat.pow_succ]
    omega

#print axioms identities
#print axioms divisorLift
#print axioms closed
end SumShift
