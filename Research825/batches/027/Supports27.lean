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

/-! Equality in the column moment bound for maximally sparse rows. -/
namespace Supports27

def mass : List Nat → Nat
 | [] => 0
 | x :: xs => x + mass xs

def energy : List Nat → Nat
 | [] => 0
 | x :: xs => x*x + energy xs

theorem upper (b : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ b) :
    energy xs ≤ b * mass xs := by
  induction xs with
  | nil => simp [energy, mass]
  | cons x xs ih =>
    rw [energy, mass, Nat.mul_add]
    exact Nat.add_le_add (Nat.mul_le_mul_right x (h x (by simp)))
      (ih (fun y hy => h y (by simp [hy])))

theorem extremal (b : Nat) (xs : List Nat) (h : ∀ x ∈ xs, x ≤ b)
    (e : energy xs = b * mass xs) : ∀ x ∈ xs, x = 0 ∨ x = b := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have t : ∀ y ∈ xs, y ≤ b := fun y hy => h y (by simp [hy])
    have u := upper b xs t
    have v := h x (by simp)
    have w := Nat.mul_le_mul_right x v
    rw [energy, mass, Nat.mul_add] at e
    intro y hy
    rcases List.mem_cons.mp hy with same | tail
    · subst y
      by_cases zero : x = 0
      · exact Or.inl zero
      right
      apply Classical.byContradiction
      intro ne
      have := Nat.mul_lt_mul_of_pos_right (show x < b by omega) (show 0 < x by omega)
      omega
    · exact ih t (by omega) y tail

theorem parity58 (m : Nat) (h : 4*m = 58*59) : False := by omega

#print axioms upper
#print axioms extremal
#print axioms parity58
end Supports27
