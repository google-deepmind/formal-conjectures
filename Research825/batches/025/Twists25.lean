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

/-! Integer character transform for elementary abelian two-groups. -/
namespace Twists25

inductive Word : Nat → Type where
  | nil : Word 0
  | bit {n} (b : Bool) (x : Word n) : Word (n+1)
deriving DecidableEq

open Word

def identityWord : (n : Nat) → Word n
  | 0 => nil
  | n+1 => bit false (identityWord n)

def chi : {n : Nat} → Word n → Word n → Int
  | _, nil, nil => 1
  | _, bit b x, bit c y => if b && c then -(chi x y) else chi x y

def total : {n : Nat} → (Word n → Int) → Int
  | 0, f => f nil
  | _+1, f => total (fun x => f (bit false x)) + total (fun x => f (bit true x))

def transform {n : Nat} (f : Word n → Int) (y : Word n) : Int :=
  total fun x => f x * chi x y

theorem symmetric {n : Nat} (x y : Word n) : chi x y = chi y x := by
  induction x with
  | nil => cases y; rfl
  | bit b x ih =>
    cases y with
    | bit c y =>
      cases b <;> cases c <;> simp [chi, ih y]

theorem trivial {n : Nat} (x : Word n) : chi x (identityWord n) = 1 := by
  induction x with
  | nil => rfl
  | bit b x ih => simp [identityWord, chi, ih]

theorem negative {n : Nat} (f : Word n → Int) :
    total (fun x => -(f x)) = -(total f) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total, total, ih, ih]
    omega

theorem total_add {n : Nat} (a b : Word n → Int) :
    total (fun x => a x + b x) = total a + total b := by
  induction n with
  | zero => rfl
  | succ n step =>
    rw [total, total, total, step, step]
    omega

theorem add {n : Nat} (f g : Word n → Int) :
    transform (fun x => f x + g x) = fun y => transform f y + transform g y := by
  funext y
  simp only [transform, Int.add_mul, total_add]

theorem even {n : Nat} (f : Word (n+1) → Int) (y : Word n) :
    transform f (bit false y) = transform (fun x => f (bit false x)) y +
      transform (fun x => f (bit true x)) y := by
  unfold transform
  rw [total]
  simp [chi]

theorem odd {n : Nat} (f : Word (n+1) → Int) (y : Word n) :
    transform f (bit true y) = transform (fun x => f (bit false x)) y -
      transform (fun x => f (bit true x)) y := by
  unfold transform
  rw [total]
  simp only [chi, Bool.false_and, Bool.true_and, Bool.false_eq_true, ↓reduceIte,
    Int.mul_neg, negative]
  omega

theorem subtract {n : Nat} (f g : Word n → Int) :
    transform (fun x => f x - g x) = fun y => transform f y - transform g y := by
  simp only [Int.sub_eq_add_neg, add]
  funext y
  unfold transform
  simp only [Int.neg_mul, negative]

theorem inversion {n : Nat} (f : Word n → Int) (y : Word n) :
    transform (transform f) y = 2^n * f y := by
  induction y with
  | nil => simp [transform, total, chi]
  | @bit n b y ih =>
    cases b
    · rw [even]
      simp only [even, odd, add, subtract, ih, Int.pow_succ, Int.mul_assoc,
        Int.mul_left_comm (2^n) 2]
      omega
    · rw [odd]
      simp only [even, odd, add, subtract, ih, Int.pow_succ, Int.mul_assoc,
        Int.mul_left_comm (2^n) 2]
      omega

theorem trace {n : Nat} (m : Word n → Int) :
    transform m (identityWord n) = total m := by
  simp [transform, trivial]

def delta {n : Nat} (a x : Word n) : Int := if a = x then 1 else 0

theorem impulse {n : Nat} (a : Word n) : transform (delta a) = chi a := by
  induction a with
  | nil =>
    funext y
    cases y
    simp [transform, total, delta]
  | @bit n b a ih =>
    have zeroFn (y : Word n) : transform (fun _ => 0) y = 0 := by
      have h := congrFun (add (fun _ => 0) (fun _ => 0)) y
      simp only [Int.zero_add] at h
      omega
    unfold delta at ih
    funext y
    cases y with
    | bit c y =>
      cases b <;> cases c <;> simp only [even, odd, chi, Bool.false_and, Bool.true_and,
        Bool.false_eq_true, ↓reduceIte, delta, Word.bit.injEq, and_true, true_and,
        Bool.true_eq_false, false_and, ih, zeroFn] <;>
        omega

theorem orthogonal {n : Nat} (a b : Word n) :
    total (fun x => chi a x * chi x b) = if a = b then (2 : Int)^n else 0 := by
  have h := inversion (delta a) b
  rw [impulse] at h
  change transform (chi a) b = _
  rw [h, delta]
  split <;> simp

#print axioms total_add
#print axioms impulse
#print axioms orthogonal
#print axioms symmetric
#print axioms trivial
#print axioms negative
#print axioms add
#print axioms even
#print axioms odd
#print axioms subtract
#print axioms inversion
#print axioms trace
end Twists25
