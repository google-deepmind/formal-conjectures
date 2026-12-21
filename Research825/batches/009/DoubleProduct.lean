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

/-! Indexed witnesses. A i and B i index elements of the two finite sets.
The subtraction rule is the additive identity used for the sign change. -/
namespace DoubleProduct

variable {I H : Type} {A B : I → Type} [Add H] [Neg H]
variable (a : (i : I) → A i → H) (b : (i : I) → B i → H)

def Unique : Prop :=
  ∀ i x y u v, a i x + b i y = a i u + b i v → x = u ∧ y = v

def Green : Prop :=
  Unique a b ∧ ∀ i j k x y u v,
    a i x + b i y = a j u + b k v → j = k

def Cks : Prop :=
  Unique a b ∧ ∀ i j k x y u v,
    a i x + b j y = a j u + b k v → i = k

theorem flip
    (move : ∀ x y u v : H, x + -y = u + -v ↔ x + v = u + y) :
    Green a b ↔ Cks a (fun i y => -b i y) := by
  constructor
  · rintro ⟨single,cross⟩
    constructor
    · intro i x y u v eq
      obtain ⟨hx,hy⟩ := single i x v u y ((move _ _ _ _).mp eq)
      exact ⟨hx,hy.symm⟩
    · intro i j k x y u v eq
      exact cross j i k u y x v ((move _ _ _ _).mp eq).symm
  · rintro ⟨single,cross⟩
    constructor
    · intro i x y u v eq
      obtain ⟨hx,hy⟩ := single i x v u y ((move _ _ _ _).mpr eq)
      exact ⟨hx,hy.symm⟩
    · intro i j k x y u v eq
      exact cross j i k u y x v ((move _ _ _ _).mpr eq.symm)

set_option exponentiation.threshold 512 in
/-- Uniform CKSU obstruction after clearing denominators at epsilon = 1/16. -/
theorem obstruction (n m h : Nat) (hn : 1 < n)
    (cksu : n^8 * m^9 ≤ h^12)
    (size : n^31 ≤ m^16) (ambient : h^16 ≤ n^33) : False := by
  have main := Nat.pow_le_pow_left cksu 16
  rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
      show 9 * 16 = 16 * 9 by decide, show 12 * 16 = 16 * 12 by decide,
      Nat.pow_mul m 16 9, Nat.pow_mul h 16 12] at main
  have t := Nat.le_trans (Nat.mul_le_mul_left (n^(8*16)) (Nat.pow_le_pow_left size 9))
    (Nat.le_trans main (Nat.pow_le_pow_left ambient 12))
  rw [← Nat.pow_mul, ← Nat.pow_add, ← Nat.pow_mul] at t
  exact Nat.not_le_of_lt (Nat.pow_lt_pow_of_lt hn (by decide : 33*12 < 8*16+31*9)) t

#print axioms flip
#print axioms obstruction
end DoubleProduct
