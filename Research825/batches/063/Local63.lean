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

namespace Local63

variable {V : Type}

def sum : List V → (V → Nat) → Nat
  | [], _ => 0
  | x::xs, f => f x + sum xs f

theorem plus (xs : List V) (f g : V → Nat) :
    sum xs (fun x => f x + g x) = sum xs f + sum xs g := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [sum,ih]; omega

theorem times (xs : List V) (c : Nat) (f : V → Nat) :
    sum xs (fun x => c*f x) = c*sum xs f := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp only [sum,ih,Nat.mul_add]

theorem constant (xs : List V) (c : Nat) :
    sum xs (fun _ => c) = c*xs.length := by
  induction xs with
  | nil => simp [sum]
  | cons x xs ih => simp only [sum,ih,List.length_cons,Nat.mul_succ,Nat.add_comm]

theorem swap (xs ys : List V) (f : V → V → Nat) :
    sum xs (fun x => sum ys (f x)) = sum ys (fun y => sum xs (fun x => f x y)) := by
  induction xs with
  | nil => simp [sum,constant]
  | cons x xs ih => simp only [sum,plus,ih]

structure Model (V : Type) where
  vs : List V
  size : vs.length = 99
  A : V → V → Nat
  D : V → V → Nat
  sym : ∀ x y, A x y = A y x
  bit : ∀ x y, A x y ≤ 1
  spot : ∀ x (f : V → Nat), sum vs (fun z => D x z * f z) = f x
  mass : ∀ x, sum vs (D x) = 1
  common : ∀ x y, sum vs (fun z => A x z * A y z) + A x y + 2 * D x y =
    2 + sum vs (A x) * D x y

variable (G : Model V)

def deg (x : V) := sum G.vs (G.A x)
def meet (x y : V) := sum G.vs (fun z => G.A x z * G.A y z)
def walks (x y : V) := sum G.vs (fun z => G.A x z * meet G y z)

theorem reversible (x y : V) : walks G x y = walks G y x := by
  unfold walks meet
  simp only [← times]
  rw [swap]
  congr 1
  funext i
  congr 1
  funext j
  rw [G.sym j i,Nat.mul_left_comm]

theorem score (x y : V) :
    walks G x y + meet G x y + 2 * G.A x y = 2 * deg G x + deg G y * G.A x y := by
  have t : ∀ z, G.A x z * meet G y z + G.A x z * G.A y z +
      2 * (G.D y z * G.A x z) =
      2 * G.A x z + deg G y * (G.D y z * G.A x z) := by
    intro z
    have e := congrArg (fun a => a * G.A x z) (G.common y z)
    change (meet G y z + G.A y z + 2*G.D y z) * G.A x z =
      (2 + deg G y * G.D y z) * G.A x z at e
    rw [Nat.add_mul,Nat.add_mul,Nat.add_mul,Nat.mul_assoc 2,Nat.mul_assoc (deg G y),
        Nat.mul_comm (meet G y z),Nat.mul_comm (G.A y z)] at e
    exact e
  have a := congrArg (sum G.vs) (funext t)
  simp only [plus,times,G.spot] at a
  exact a

theorem regular (x y : V) : deg G x = deg G y := by
  have a := score G x y
  have b := score G y x
  have c : meet G y x = meet G x y := by
    unfold meet
    congr 1
    funext z
    apply Nat.mul_comm
  rw [reversible G y x,c,G.sym y x] at b
  have h := G.bit x y
  have h' : G.A x y = 0 ∨ G.A x y = 1 := by omega
  rcases h' with t|t <;> rw [t] at a b <;> simp only [Nat.mul_zero,Nat.mul_one] at a b <;> omega

theorem row (x : V) : sum G.vs (meet G x) = deg G x * deg G x := by
  change sum G.vs (fun y => sum G.vs (fun z => G.A x z * G.A y z)) = _
  rw [swap]
  have e : ∀ z, sum G.vs (fun y => G.A x z * G.A y z) = deg G x * G.A x z := by
    intro z
    rw [times,Nat.mul_comm (deg G x),regular G x z]
    congr 1
    unfold deg
    congr 1
    funext y
    apply G.sym
  simp only [e]
  exact times G.vs (deg G x) (G.A x)

theorem degreeSquare (x : V) : deg G x * deg G x = 196 := by
  have t : ∀ y, meet G x y + G.A x y + 2 * G.D x y = 2 + deg G x * G.D x y :=
    G.common x
  have a := congrArg (sum G.vs) (funext t)
  simp only [plus,times,row,constant,G.size,G.mass] at a
  change deg G x * deg G x + deg G x + 2 * 1 = 2 * 99 + deg G x * 1 at a
  omega

theorem degree (x : V) : deg G x = 14 := by
  have a := degreeSquare G x
  by_cases h : deg G x ≤ 13
  · have := Nat.mul_le_mul h h
    omega
  by_cases j : 15 ≤ deg G x
  · have := Nat.mul_le_mul j j
    omega
  omega

theorem threeWalks (x y : V) :
    walks G x y + meet G x y = 28 + 12 * G.A x y := by
  have a := score G x y
  rw [degree,degree] at a
  omega

def four (x y : V) := sum G.vs (fun z => G.A x z * walks G y z)

theorem fourWalks (x y : V) :
    four G x y + walks G x y = 392 + 12 * meet G x y := by
  have t : ∀ z, G.A x z * walks G y z + G.A x z * meet G y z =
      28 * G.A x z + 12 * (G.A x z * G.A y z) := by
    intro z
    rw [← Nat.mul_add,threeWalks,Nat.mul_add,Nat.mul_comm (G.A x z) 28,
      Nat.mul_left_comm (G.A x z) 12]
  have a := congrArg (sum G.vs) (funext t)
  simp only [plus,times] at a
  change four G x y + walks G x y = 28 * deg G x + 12 * meet G x y at a
  rw [degree] at a
  exact a

theorem profile (x y : V) (h : G.D x y = 0) :
    (G.A x y = 0 ∧ walks G x y = 26 ∧ four G x y = 390) ∨
    (G.A x y = 1 ∧ walks G x y = 39 ∧ four G x y = 365) := by
  have a := threeWalks G x y
  have b := fourWalks G x y
  have c := G.common x y
  change meet G x y + G.A x y + 2 * G.D x y = 2 + deg G x * G.D x y at c
  rw [h,Nat.mul_zero (deg G x)] at c
  have d := G.bit x y
  omega

#print axioms fourWalks
#print axioms profile
#print axioms plus
#print axioms times
#print axioms constant
#print axioms swap
#print axioms reversible
#print axioms score
#print axioms regular
#print axioms row
#print axioms degreeSquare
#print axioms degree
#print axioms threeWalks
end Local63
