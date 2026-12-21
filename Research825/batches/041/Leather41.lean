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

namespace Leather41

def a : Nat → Nat
  | 0 => 1
  | 1 => 2
  | k + 2 => 3 * a (k + 1) ^ 2 - 2 * a k ^ 4

theorem basic (k : Nat) : 0 < a k ∧ 2 * a k ^ 2 ≤ a (k+1) := by
  induction k with
  | zero => decide
  | succ k ih =>
    have h := Nat.pow_le_pow_left ih.2 2
    rw [Nat.mul_pow, ← Nat.pow_mul] at h
    have hp : 0 < a k ^ 2 := Nat.pow_pos ih.1
    have he : a (k+2) = 3 * a (k+1) ^ 2 - 2 * a k ^ 4 := a.eq_3 k
    change 4 * a k ^ 4 ≤ a (k+1) ^ 2 at h
    change 0 < a (k+1) ∧ 2 * a (k+1) ^ 2 ≤ a (k+2)
    omega

theorem step (k : Nat) : a k ^ 2 < a (k+1) := by
  have hp : 0 < a k ^ 2 := Nat.pow_pos (basic k).1
  have hb := (basic k).2
  omega

set_option maxRecDepth 8192
set_option maxHeartbeats 2000000
set_option exponentiation.threshold 2048

theorem narrow (n : Nat) :
    27320506893 * a (10+n) ^ 2 ≤ 10000000000 * a (10+n+1) ∧
    10000000000 * a (10+n+1) ≤ 27320508076 * a (10+n) ^ 2 := by
  induction n with
  | zero => decide
  | succ n ih =>
    have l := Nat.pow_le_pow_left ih.1 2
    have u := Nat.pow_le_pow_left ih.2 2
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul] at l u
    rw [show (2 : Nat) * 2 = 4 from rfl] at l u
    have he : a (10+n+2) = 3 * a (10+n+1) ^ 2 - 2 * a (10+n) ^ 4 := a.eq_3 (10+n)
    change 27320506893 * a (10+n+1) ^ 2 ≤ 10000000000 * a (10+n+2) ∧
      10000000000 * a (10+n+2) ≤ 27320508076 * a (10+n+1) ^ 2
    omega

theorem enclosure :
    228014207208 ^ 1024 * 10000000000 < 100000000000 ^ 1024 * (27320506893 * a 10) ∧
    100000000000 ^ 1024 * (27320508076 * a 10) < 228014207219 ^ 1024 * 10000000000 := by
  decide

#print axioms basic
#print axioms step
#print axioms narrow
#print axioms enclosure

end Leather41
