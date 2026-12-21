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

namespace Orbit61

def C (n : Nat) := if n%2=0 then n/2 else 3*n+1
def T (n : Nat) := C n / (if n%2=0 then 1 else 2)

def run (f : Nat → Nat) : Nat → Nat → Nat
  | 0, x => x
  | k+1, x => run f k (f x)

def odds : Nat → Nat → Nat
  | 0, _ => 0
  | k+1, x => odds k (T x) + x%2

theorem append (f : Nat → Nat) (k l x : Nat) :
    run f (k+l) x = run f l (run f k x) := by
  induction k generalizing x with
  | zero => rw [Nat.zero_add,run]
  | succ k ih => rw [Nat.succ_add,run,run,ih]

theorem shortcut (x : Nat) : T x = if x%2=0 then x/2 else (3*x+1)/2 := by
  unfold T C
  split <;> simp

theorem simulated (x : Nat) : run C (1+x%2) x = T x := by
  rw [shortcut]
  split
  next h => rw [h]; simp [run,C,h]
  next h =>
    have e : x%2=1 := by omega
    have d : (3*x+1)%2=0 := by omega
    rw [e]
    simp [run,C,h,d]

theorem tracking (k x : Nat) : run C (k+odds k x) x = run T k x := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih =>
    rw [odds,show k+1+(odds k (T x)+x%2) = 1+x%2+(k+odds k (T x)) by omega,
      append,simulated,ih,run]

theorem scaledStep (x k q : Nat) :
    T (x+2^(k+1)*q) = T x+2^k*(3^(x%2)*q) := by
  rw [shortcut,shortcut,Nat.pow_succ,Nat.mul_assoc,← Nat.mul_assoc (2^k) 2 q,
      Nat.mul_comm (2^k) 2, Nat.mul_assoc]
  have h : (x+2*(2^k*q))%2=x%2 := by omega
  rw [h]
  split
  next h0 => rw [h0,Nat.pow_zero,Nat.one_mul]; omega
  next h1 =>
    have e : x%2=1 := by omega
    rw [e,Nat.pow_one,← Nat.mul_assoc (2^k) 3 q,Nat.mul_comm (2^k) 3,Nat.mul_assoc]
    omega

theorem affine (k x q : Nat) :
    odds k (x+2^k*q) = odds k x ∧
    run T k (x+2^k*q) = run T k x+3^(odds k x)*q := by
  induction k generalizing x q with
  | zero => simp [run,odds]
  | succ k ih =>
    have e : (x+2^(k+1)*q)%2=x%2 := by
      rw [Nat.pow_succ,Nat.mul_comm (2^k) 2,Nat.mul_assoc]
      omega
    obtain ⟨a,b⟩ := ih (T x) (3^(x%2)*q)
    rw [odds,odds,run,run,scaledStep,e,a,b,Nat.pow_add,Nat.mul_assoc]
    exact ⟨rfl,rfl⟩

theorem ordinaryAffine (k x q : Nat) :
    run C (k+odds k x) (x+2^k*q) = run T k x+3^(odds k x)*q := by
  obtain ⟨a,b⟩ := affine k x q
  rw [←a,tracking,b,a]

theorem cylinder {k x : Nat} (drop : run T k x < x) (slope : 3^(odds k x) ≤ 2^k)
    (q : Nat) : run C (k+odds k x) (x+2^k*q) < x+2^k*q := by
  rw [ordinaryAffine]
  exact Nat.add_lt_add_of_lt_of_le drop (Nat.mul_le_mul_right q slope)

theorem staysPositive (k x : Nat) (h : 0 < x) : 0 < run C k x := by
  induction k generalizing x with
  | zero => exact h
  | succ k ih =>
    rw [run]
    apply ih
    unfold C
    split <;> omega

theorem descent :
    (∀ x, 0 < x → ∃ k, run C k x = 1) ↔
      (∀ x, 1 < x → ∃ k, run C k x < x) := by
  constructor
  · intro h x hx
    obtain ⟨k,e⟩ := h x (by omega)
    exact ⟨k,by omega⟩
  · intro h x
    induction x using Nat.strongRecOn with
    | ind x ih =>
      intro hx
      by_cases a : x = 1
      · exact ⟨0,a⟩
      obtain ⟨k,e⟩ := h x (by omega)
      obtain ⟨l,d⟩ := ih _ e (staysPositive k x hx)
      exact ⟨k+l,by rw [append,d]⟩

set_option maxRecDepth 8192 in
theorem class27 (q : Nat) :
    run C 96 (27+2^59*q) = 23+3^37*q := by
  have a : odds 59 27 = 37 := by decide
  have b : run T 59 27 = 23 := by decide
  have h := ordinaryAffine 59 27 q
  rw [a,b] at h
  exact h

theorem oneSlope (x : Nat) : 3^(x%2)*x ≤ 2*T x := by
  rw [shortcut]
  split
  next h => rw [h,Nat.pow_zero]; omega
  next h =>
    rw [show x%2=1 by omega,Nat.pow_one]
    omega

theorem lower (k x : Nat) : 3^(odds k x)*x ≤ 2^k*run T k x := by
  induction k generalizing x with
  | zero => simp [run,odds]
  | succ k ih =>
    rw [odds,run,Nat.pow_add,Nat.pow_succ,Nat.mul_assoc,Nat.mul_assoc (2^k)]
    have a := Nat.mul_le_mul_left (3^(odds k (T x))) (oneSlope x)
    have b := Nat.mul_le_mul_left 2 (ih (T x))
    rw [Nat.mul_left_comm _ 2] at a
    rw [Nat.mul_left_comm (2^k) 2]
    exact Nat.le_trans a b

theorem autoSlope {k x : Nat} (h : run T k x < x) : 3^(odds k x) < 2^k := by
  have a := lower k x
  have b := Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (n := k) (by decide : 0 < 2))
  by_cases z : 2^k ≤ 3^(odds k x)
  · have := Nat.mul_le_mul_right x z
    omega
  · omega

theorem liftDrop {k x : Nat} (h : run T k x < x) (q : Nat) :
    run C (k+odds k x) (x+2^k*q) < x+2^k*q :=
  cylinder h (Nat.le_of_lt (autoSlope h)) q

#print axioms oneSlope
#print axioms lower
#print axioms autoSlope
#print axioms liftDrop
#print axioms append
#print axioms shortcut
#print axioms simulated
#print axioms tracking
#print axioms scaledStep
#print axioms affine
#print axioms ordinaryAffine
#print axioms cylinder
#print axioms staysPositive
#print axioms descent
#print axioms class27
end Orbit61
