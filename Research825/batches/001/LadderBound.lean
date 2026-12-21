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

/- Integer arithmetic following the counting and convexity arguments of 008.md.
The hypothesis on the count in transfer is a separate mathematical obligation. -/
namespace LadderBound

def den (n : Nat) := max 1 (n - 1)
def q (m : Nat) := 15*m^2 - 14*m
def f (m r : Nat) := 2*(m^2*r^3 + m*r^4 + r^5) + 42*r - (41*r^2 + 4*m*r)

/-- Lower estimate on the normalized count, scaled by the fourth power of den. -/
def bound (n m : Nat) : Nat :=
  let d := den n
  let t := m*(m - 1)
  let a := t/d
  let b := t%d
  let L := 2*m^5 - q m + 5*((d-b)*f m a + b*f m (a+1))
  let v := max d t
  let bonus := if 10 ≤ m then
    5*m*(m-1)*(m-2)*(v^4 + (m-5)*v^2*d^2 + 13*d^4 - (m*d^4 + 9*v*d^3))
    else 0
  L*d^4 + bonus

def test (n m : Nat) : Bool :=
  if 4*m < n then decide (m^15 * (den n)^4 ≤ n^6 * bound n m) else true

def allCases : Bool := (List.range 73).all fun n => (List.range 19).all (test n)

set_option maxHeartbeats 6000000 in
theorem checked : allCases = true := by decide +kernel

theorem sparseArithmetic (n m : Nat) (hn : n ≤ 72) (hm : 4*m < n) :
    m^15 * (den n)^4 ≤ n^6 * bound n m := by
  have a := checked
  unfold allCases at a
  have b := List.all_eq_true.mp a n (List.mem_range.mpr (by omega))
  have c := List.all_eq_true.mp b m (List.mem_range.mpr (by omega))
  simpa [test, hm] using c

theorem transfer (n m T : Nat) (hn : n ≤ 72) (hm : 4*m < n)
    (hcount : n * bound n m ≤ T * (den n)^4) : m^15 ≤ T * n^5 := by
  have h := sparseArithmetic n m hn hm
  have h1 := Nat.mul_le_mul_left (n^5) hcount
  have h2 : m^15 * (den n)^4 ≤ T * n^5 * (den n)^4 := by
    refine Nat.le_trans h ?_
    rw [show n^6 = n^5 * n from Nat.pow_succ n 5]
    simpa only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using h1
  have hp : 0 < den n := by unfold den; omega
  rw [Nat.mul_comm _ ((den n)^4), Nat.mul_comm (T * n^5)] at h2
  exact Nat.le_of_mul_le_mul_left h2 (Nat.pow_pos hp)

end LadderBound

#print axioms LadderBound.checked
#print axioms LadderBound.sparseArithmetic
#print axioms LadderBound.transfer
