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

/-! Integer moment bounds for the multiplicities of a union. -/
namespace Incidence

def support (R : List Nat) := (R.filter (fun x => x != 0)).length

def squares (R : List Nat) := (R.map fun x => x * x).sum

def pairs (R : List Nat) := (R.map fun x => x * (x - 1)).sum

theorem decompose (R : List Nat) : squares R = R.sum + pairs R := by
  induction R with
  | nil => rfl
  | cons x R ih =>
    have h : x*x = x + x*(x-1) := by
      cases x with
      | zero => rfl
      | succ y => rw [Nat.succ_sub_one, Nat.mul_succ (y+1) y, Nat.add_comm]
    unfold squares pairs at *
    simp only [List.map_cons, List.sum_cons, h, ih]
    omega

theorem cross (x y : Nat) : x*y + y*x ≤ x*x + y*y := by
  rcases Nat.le_total x y with h | h
  · have hh := Nat.mul_le_mul_right (y-x) h
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hh
    have := Nat.mul_le_mul_left y h
    omega
  · have hh := Nat.mul_le_mul_right (x-y) h
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib] at hh
    have := Nat.mul_le_mul_left x h
    omega

theorem row (x : Nat) (R : List Nat) :
    x*R.sum + R.sum*x ≤ support R*(x*x) + squares R := by
  induction R with
  | nil => simp [squares, support]
  | cons y R ih =>
    have h := cross x y
    unfold squares support at *
    by_cases hy : y = 0
    · simpa [hy] using ih
    · simp [hy, Nat.succ_mul, Nat.add_mul, Nat.mul_add]
      omega

theorem cauchy (R : List Nat) : R.sum*R.sum ≤ support R * squares R := by
  induction R with
  | nil => simp
  | cons x R ih =>
    have h := row x R
    unfold squares support at *
    by_cases hx : x = 0
    · simpa [hx] using ih
    · simp [hx, Nat.succ_mul, Nat.mul_add, Nat.add_mul]
      omega

theorem union_bound (R : List Nat) :
    R.sum * R.sum ≤ support R * (R.sum + pairs R) := by
  rw [← decompose]
  exact cauchy R

theorem linear (R : List Nat) (N q C : Nat)
    (hl : N ≤ q * R.sum) (hu : R.sum ≤ N) (hc : pairs R ≤ C*N) :
    N ≤ q*q*(C+1)*support R := by
  by_cases hn : N = 0
  · simp [hn]
  apply Nat.le_of_mul_le_mul_left _ (Nat.pos_of_ne_zero hn)
  calc
    N*N ≤ q*R.sum*(q*R.sum) := Nat.mul_le_mul hl hl
    _ = q*q*(R.sum*R.sum) := by rw [Nat.mul_mul_mul_comm]
    _ ≤ q*q*(support R * (R.sum+pairs R)) := Nat.mul_le_mul_left _ (union_bound R)
    _ ≤ q*q*(support R * (N+C*N)) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (Nat.add_le_add hu hc))
    _ = N*(q*q*(C+1)*support R) := by
      rw [Nat.mul_comm N _, Nat.add_comm N, ← Nat.succ_mul, Nat.mul_left_comm (support R),
        ← Nat.mul_assoc, ← Nat.mul_assoc]

theorem tangent (x t : Nat) :
    t*x + t*x ≤ x*(x-1) + t*(t+1) := by
  have he : x*x = x + x*(x-1) := by
    cases x with
    | zero => rfl
    | succ y => rw [Nat.succ_sub_one, Nat.mul_succ (y+1) y, Nat.add_comm]
  rcases Nat.lt_or_ge t x with h | h
  · have hh := Nat.mul_le_mul_right (x-t) (Nat.succ_le_of_lt h)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
      Nat.succ_mul, Nat.succ_mul, Nat.mul_comm x t] at hh
    have hg := Nat.mul_le_mul_left x (Nat.le_of_lt h)
    rw [Nat.mul_comm x t] at hg
    rw [Nat.mul_succ]
    omega
  · have hh := Nat.mul_le_mul_right (t-x) (show x ≤ t+1 by omega)
    rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib,
      Nat.succ_mul, Nat.succ_mul, Nat.mul_comm x t] at hh
    have hg := Nat.mul_le_mul_left t h
    rw [Nat.mul_succ]
    omega

theorem discrete (R : List Nat) (t : Nat) :
    t*R.sum + t*R.sum ≤ pairs R + t*(t+1)*support R := by
  induction R with
  | nil => simp
  | cons x R ih =>
    have h := tangent x t
    unfold pairs support at *
    by_cases hx : x = 0
    · simpa [hx] using ih
    · simp only [List.map_cons, List.sum_cons, Nat.mul_add t x]
      rw [List.filter_cons, if_pos (by simp [hx]), List.length_cons, Nat.mul_succ _ (List.length _)]
      omega

#print axioms tangent
#print axioms discrete
#print axioms decompose
#print axioms cross
#print axioms row
#print axioms cauchy
#print axioms union_bound
#print axioms linear
end Incidence
