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
namespace Lift67

def base (a b c : Nat) := a+b+c+2*(a*b*c)
def high (a b c r s t : Nat) := base a b c + 2*(r*s*t)

variable {a b c r s t d : Nat}

theorem oneSquare (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    a * high a b c r s t + 1 = (a*t+r*s)*(a*t+r*s) := by
  symm
  calc
    _ = a*a*(t*t) + r*r*(s*s) + (a*t*(r*s)+a*t*(r*s)) := by
      simp only [Nat.add_mul, Nat.mul_add]
      ac_rfl
    _ = _ := by
      rw [hr,hs,ht]
      simp only [high, base, Nat.two_mul, Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one]
      ac_rfl

theorem productSquare (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    (r*s*t)*(r*s*t) = (a*b+1)*(a*c+1)*(b*c+1) := by
  rw [←hr,←hs,←ht]
  ac_rfl

def Joins (a b c d : Nat) :=
  max a (max b c) < d ∧ ∃ x y z : Nat, a*d+1=x*x ∧ b*d+1=y*y ∧ c*d+1=z*z

theorem regular (ha : 0 < a) (hb : 0 < b)
    (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    Joins a b c (high a b c r s t) := by
  refine ⟨by unfold high base; omega, a*t+r*s, b*s+r*t, c*r+s*t, oneSquare hr hs ht, ?_, ?_⟩
  · have eq : high a b c r s t = high b a c r t s := by unfold high base; ac_rfl
    rw [eq]
    exact oneSquare (by rw [Nat.mul_comm b a,hr]) ht hs
  · have eq : high a b c r s t = high c a b s t r := by unfold high base; ac_rfl
    rw [eq]
    exact oneSquare (by rw [Nat.mul_comm c a,hs]) (by rw [Nat.mul_comm c b,ht]) hr

theorem sqrtOrder {x y : Nat} (h : x*x ≤ y*y) : x ≤ y := by
  by_cases z : x ≤ y
  · exact z
  have p := Nat.mul_le_mul (show y+1 ≤ x by omega) (show y+1 ≤ x by omega)
  simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one] at p
  omega

theorem median (bc : b ≤ c) (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    a*b*c+b ≤ r*s*t := by
  have aux : b*b*(a*c+1) ≤ r*r*(t*t) := by
    rw [hr,ht]
    simp only [Nat.add_mul,Nat.mul_add,Nat.mul_one,Nat.one_mul]
    rw [show b*b*(a*c) = a*b*(b*c) by ac_rfl]
    have := Nat.mul_le_mul_left b bc
    omega
  apply sqrtOrder
  rw [show a*b*c+b = b*(a*c+1) by rw [Nat.mul_add,Nat.mul_one]; ac_rfl]
  rw [← hs]
  rw [show b*(s*s)*(b*(s*s)) = b*b*(s*s)*(s*s) by ac_rfl]
  rw [show r*s*t*(r*s*t) = r*r*(t*t)*(s*s) by ac_rfl]
  rw [hs]
  exact Nat.mul_le_mul_right _ aux

def delta (a b c d : Nat) := (d - base a b c) + (base a b c - d)

theorem criterion (ab : a ≤ b) (bc : b ≤ c) (cd : c < d)
    (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    d = high a b c r s t ↔
    delta a b c d * delta a b c d = 4*((a*b+1)*(a*c+1)*(b*c+1)) := by
  have v := median bc hr hs ht
  rw [← productSquare hr hs ht, show (4 : Nat) = 2*2 by decide,
      show 2*2*(r*s*t*(r*s*t)) = 2*(r*s*t)*(2*(r*s*t)) by ac_rfl]
  constructor
  · intro j
    have e : delta a b c d = 2*(r*s*t) := by unfold delta; unfold high at j; omega
    rw [e]
  · intro j
    have u := sqrtOrder (Nat.le_of_eq j)
    have w := sqrtOrder (Nat.le_of_eq j.symm)
    unfold delta base at u w
    unfold high base
    omega

theorem reduction (ab : a ≤ b) (bc : b ≤ c)
    (hr : r*r = a*b+1) (hs : s*s = a*c+1) (ht : t*t = b*c+1) :
    (∀ d, Joins a b c d → d = high a b c r s t) ↔
    (∀ d, Joins a b c d →
      delta a b c d * delta a b c d = 4*((a*b+1)*(a*c+1)*(b*c+1))) := by
  constructor
  · intro h d hd
    exact (criterion ab bc (by have := hd.1; omega) hr hs ht).mp (h d hd)
  · intro h d hd
    exact (criterion ab bc (by have := hd.1; omega) hr hs ht).mpr (h d hd)

#print axioms oneSquare
#print axioms productSquare
#print axioms regular
#print axioms sqrtOrder
#print axioms median
#print axioms criterion
#print axioms reduction
end Lift67
