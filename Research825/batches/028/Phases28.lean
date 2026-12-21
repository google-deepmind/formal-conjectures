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

/-! Arithmetic and parity steps after evaluating two frame moments. -/
namespace Phases28

theorem obstruction (d : Nat) (h : 4 ≤ d) :
    4 < (d-2)*(d-2)*(d+1) := by
  have a : 1 ≤ (d-2)*(d-2) := Nat.mul_pos (by omega) (by omega)
  have := Nat.mul_le_mul_right (d+1) a
  omega

theorem primeTest (d p : Nat) (h : 2 ≤ p) (e : p ∣ d+1)
    (f : p ∣ d*d) : False := by
  have t : p ∣ (d+1)*d := by
    obtain ⟨k,hk⟩ := e
    exact ⟨k*d, by rw [hk,Nat.mul_assoc]⟩
  rw [Nat.add_mul, Nat.one_mul] at t
  have z : p ∣ d := (Nat.dvd_add_iff_right f).mpr t
  have u : p ∣ 1 := (Nat.dvd_add_iff_right z).mpr e
  have := Nat.le_of_dvd (by decide : 0 < 1) u
  omega

theorem deficit (a b : Int) :
    8*(a*b - (2*a*a - b*b)) + (4*a-b)*(4*a-b) = 9*b*b := by
  simp only [Int.add_mul, Int.mul_add, Int.mul_sub, Int.sub_mul]
  simp only [← Int.mul_assoc]
  simp only [Int.mul_comm b a, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  simp only [← Int.mul_assoc]
  omega

theorem tripleCount (N B T : Nat) (h : N*(N-1)*B ≤ 6*T) :
    (N*(N-1)*B+5)/6 ≤ T := by omega

#print axioms obstruction
#print axioms primeTest
#print axioms deficit
#print axioms tripleCount
end Phases28
