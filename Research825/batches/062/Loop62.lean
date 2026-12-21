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
import Orbit61

namespace Loop62

open Orbit61

variable {x r q k d : Nat}

theorem oddThree (s : Nat) : 3^s % 2 = 1 := by
  induction s with
  | zero => decide
  | succ s ih => rw [Nat.pow_succ,Nat.mul_mod,ih]

theorem strict (hk : 0 < k) (hx : 0 < x) (h : run T k x = x) :
    3^(odds k x) < 2^k := by
  have a := lower k x
  rw [h,Nat.mul_comm _ x,Nat.mul_comm (2^k) x] at a
  have b := Nat.le_of_mul_le_mul_left a hx
  have t := oddThree (odds k x)
  have e : 2^k % 2 = 0 := by
    cases k with
    | zero => omega
    | succ k => rw [Nat.pow_succ,Nat.mul_mod]; simp
  omega

theorem upper (k x d : Nat) (h : x < d * 2^k) :
    run T k x < d * 3^(odds k x) := by
  induction k generalizing x d with
  | zero => simpa [run,odds] using h
  | succ k ih =>
    rw [Nat.pow_succ,← Nat.mul_assoc] at h
    have a : T x < (d * 3^(x%2)) * 2^k := by
      rw [shortcut]
      split
      next z => rw [z,Nat.pow_zero,Nat.mul_one]; omega
      next z =>
        rw [show x%2=1 by omega,Nat.pow_one,Nat.mul_right_comm d 3]
        omega
    rw [run,odds,Nat.pow_add,Nat.mul_comm _ (3^(x%2)),← Nat.mul_assoc]
    exact ih _ _ a

theorem residueUpper (h : r < 2^k) : run T k r < 3^(odds k r) := by
  simpa using upper k r 1 (by simpa)

theorem returnIff (hs : 3^(odds k r) < 2^k) :
    run T k (r+2^k*q) = r+2^k*q ↔
    run T k r = r + (2^k - 3^(odds k r))*q := by
  rw [(affine k r q).2]
  have z := congrArg (fun t => t*q) (Nat.add_sub_of_le (Nat.le_of_lt hs))
  change (3^(odds k r)+(2^k-3^(odds k r)))*q = 2^k*q at z
  rw [Nat.add_mul] at z
  omega

theorem exactReturn (hk : 0 < k) (hx : 0 < r+2^k*q) :
    run T k (r+2^k*q) = r+2^k*q ↔
    3^(odds k r) < 2^k ∧ run T k r = r + (2^k - 3^(odds k r))*q := by
  constructor
  · intro h
    have a := strict hk hx h
    rw [(affine k r q).1] at a
    exact ⟨a,(returnIff a).mp h⟩
  · rintro ⟨a,b⟩
    exact (returnIff a).mpr b

theorem candidate (hk : 0 < k) (hx : 0 < r+2^k*q)
    (h : run T k (r+2^k*q) = r+2^k*q) :
    (run T k r - r) / (2^k - 3^(odds k r)) = q := by
  obtain ⟨a,b⟩ := (exactReturn hk hx).mp h
  rw [b,Nat.add_sub_cancel_left,Nat.mul_div_cancel_left _ (by omega)]

theorem quotientBound (hk : 0 < k) (hx : 0 < r+2^k*q) (hr : r < 2^k)
    (h : run T k (r+2^k*q) = r+2^k*q) :
    r + (2^k - 3^(odds k r))*q < 3^(odds k r) := by
  rw [← ((exactReturn hk hx).mp h).2]
  exact residueUpper hr

theorem cycleBound (hk : 0 < k) (hx : 0 < x) (h : run T k x = x) :
    x%2^k + (2^k - 3^(odds k x))*(x/2^k) < 3^(odds k x) := by
  have eq := Nat.mod_add_div x (2^k)
  have a := (affine k (x%2^k) (x/2^k)).1
  rw [eq] at a
  rw [a]
  exact quotientBound hk (by rw [eq]; exact hx)
    (Nat.mod_lt _ (Nat.pow_pos (by decide))) (by rw [eq]; exact h)

theorem largerDrops (hk : 0 < k) (hx : 0 < x) (h : run T k x = x) (hq : 0 < q) :
    run T k (x+2^k*q) < x+2^k*q := by
  rw [(affine k x q).2,h]
  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right (strict hk hx h) hq) x

theorem smallerRises (hk : 0 < k) (hx : 0 < x+2^k*q)
    (h : run T k (x+2^k*q) = x+2^k*q) (hq : 0 < q) :
    x < run T k x := by
  obtain ⟨a,b⟩ := (exactReturn hk hx).mp h
  have t := Nat.mul_pos (Nat.sub_pos_of_lt a) hq
  omega

theorem zeroRun (k : Nat) : run T k 0 = 0 := by
  induction k with
  | zero => rfl
  | succ k ih => rw [run,show T 0=0 by decide,ih]

theorem residueRange (hk : 0 < k) (hx : 0 < x) (h : run T k x = x) :
    0 < x%2^k ∧ x%2^k < 3^(odds k x) := by
  have a := cycleBound hk hx h
  refine ⟨?_,by omega⟩
  have b := Nat.mod_add_div x (2^k)
  by_cases z : x%2^k = 0
  · rw [z,Nat.zero_add] at b
    have q : 0 < x/2^k := by
      by_cases w : x/2^k = 0
      · rw [w,Nat.mul_zero] at b
        omega
      · exact Nat.pos_of_ne_zero w
    have j := smallerRises (x := 0) hk (by rw [Nat.zero_add,b];exact hx)
      (by rw [Nat.zero_add,b];exact h) q
    rw [zeroRun] at j
    omega
  · omega

#print axioms largerDrops
#print axioms smallerRises
#print axioms zeroRun
#print axioms residueRange
#print axioms oddThree
#print axioms strict
#print axioms upper
#print axioms residueUpper
#print axioms returnIff
#print axioms exactReturn
#print axioms candidate
#print axioms quotientBound
#print axioms cycleBound
end Loop62
