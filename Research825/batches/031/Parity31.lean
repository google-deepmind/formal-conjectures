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

/-! Exact parity cylinders for the floor-three-halves map. -/
namespace Parity31

def orbit (x : Nat) : Nat → Nat
  | 0 => x
  | k+1 => 3 * orbit x k / 2

def evenAt (x k : Nat) : Bool := decide (orbit x k % 2 = 0)

/-- Newest parity first. True means even. -/
def bits (x : Nat) : Nat → List Bool
  | 0 => []
  | k+1 => evenAt x k :: bits x k

def score (x : Nat) : Nat → Int
  | 0 => 0
  | k+1 => if evenAt x k then score x k + 2 else score x k - 1

theorem transfer (a : Nat → Nat) (b : Nat → Int)
    (a_ini : a 0 = 8) (a_rec : ∀ n, a (n+1) = 3*a n/2)
    (b_ini : b 0 = 0) (b_rec : ∀ n, b (n+1) = if a n % 2 = 0 then b n+2 else b n-1)
    (k : Nat) : a k = orbit 8 k ∧ b k = score 8 k := by
  induction k with
  | zero => exact ⟨a_ini,b_ini⟩
  | succ k ih =>
    rw [a_rec,b_rec,ih.1,ih.2,orbit,score]
    simp [evenAt]

theorem shift (x k q : Nat) : orbit (x + 2^k*q) k = orbit x k + 3^k*q := by
  induction k generalizing q with
  | zero => simp [orbit]
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, orbit, ih, orbit, Nat.pow_succ]
    have eq : 3 * (3^k * (2*q)) = 2 * (3^k * 3 * q) := by
      simp only [Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm]
    rw [Nat.mul_add, eq, Nat.add_mul_div_left _ _ (by decide)]

theorem oddFactor (k q : Nat) : 3^k*q % 2 = q % 2 := by
  induction k generalizing q with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.mul_assoc, ih]
    omega

theorem digit (x k : Nat) :
    orbit x k % 2 = (orbit (x % 2^k) k % 2 + x / 2^k % 2) % 2 := by
  have t := shift (x % 2^k) k (x / 2^k)
  rw [Nat.mod_add_div] at t
  rw [t, Nat.add_mod, oddFactor]

theorem cylinder (x y k : Nat) : bits x k = bits y k ↔ x % 2^k = y % 2^k := by
  induction k with
  | zero => simp [bits]; omega
  | succ k ih =>
    simp only [bits, List.cons.injEq, ih, evenAt, decide_eq_decide]
    rw [digit x k, digit y k, Nat.mod_pow_succ, Nat.mod_pow_succ]
    have h : 0 < 2^k := Nat.pow_pos (by decide)
    have hx := Nat.mod_lt x h
    have hy := Nat.mod_lt y h
    have xx : x / 2^k % 2 = 0 ∨ x / 2^k % 2 = 1 := by omega
    have yy : y / 2^k % 2 = 0 ∨ y / 2^k % 2 = 1 := by omega
    rcases xx with a|a <;> rcases yy with b|b <;>
      rw [a,b] <;> simp only [Nat.mul_zero, Nat.mul_one] <;>
      constructor <;> intro H
    all_goals
      first
      | omega
      | have e : x % 2^k = y % 2^k := by omega
        have ee : orbit (x % 2^k) k = orbit (y % 2^k) k := congrArg (fun z => orbit z k) e
        omega

theorem lift (x k : Nat) (b : Bool) :
    ∃ y, y ≤ x + 2^k ∧ bits y (k+1) = b :: bits x k := by
  by_cases h : evenAt x k = b
  · exact ⟨x, Nat.le_add_right _ _, by rw [bits,h]⟩
  · have t := shift x k 1
    rw [Nat.mul_one, Nat.mul_one] at t
    have p := oddFactor k 1
    rw [Nat.mul_one] at p
    have z : evenAt (x+2^k) k = b := by
      unfold evenAt at *
      rw [t]
      cases b <;> simp at * <;> omega
    refine ⟨x+2^k, by omega, ?_⟩
    rw [bits,z,(cylinder (x+2^k) x k).mpr (by simp)]

theorem realizes (w : List Bool) :
    ∃ x, x < 2^w.length ∧ bits x w.length = w := by
  induction w with
  | nil => exact ⟨0, by decide, rfl⟩
  | cons b w ih =>
    obtain ⟨x,hx,e⟩ := ih
    obtain ⟨y,hy,r⟩ := lift x w.length b
    exact ⟨y, by rw [List.length_cons, Nat.pow_succ]; omega,
      by rw [List.length_cons, r, e]⟩

theorem score_eq (x y k : Nat) (h : bits x k = bits y k) : score x k = score y k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [bits,bits] at h
    obtain ⟨p,q⟩ := List.cons.inj h
    rw [score,score,p,ih q]

theorem extension (x k t : Nat) :
    ∃ y, bits y k = bits x k ∧ score y (k+t) = score x k - t := by
  induction t with
  | zero => exact ⟨x,rfl,by simp⟩
  | succ t ih =>
    obtain ⟨z,hz,g⟩ := ih
    obtain ⟨y,_,r⟩ := lift z (k+t) false
    rw [bits] at r
    obtain ⟨b,e⟩ := List.cons.inj r
    have q := (cylinder y z (k+t)).mp e
    have v : 2^k ∣ 2^(k+t) := ⟨2^t, Nat.pow_add _ _ _⟩
    have p := congrArg (fun a => a % 2^k) q
    simp only [Nat.mod_mod_of_dvd _ v] at p
    refine ⟨y, ((cylinder y z k).mpr p).trans hz, ?_⟩
    rw [Nat.add_succ, score, b, score_eq y z (k+t) e, g]
    simp
    omega

theorem obstruction (k : Nat) :
    ∃ y, y % 2^k = 8 % 2^k ∧ score y (3*k+1) < 0 := by
  have u : score 8 k ≤ 2*k := by
    induction k with
    | zero => simp [score]
    | succ k ih => rw [score]; split <;> omega
  obtain ⟨y,a,b⟩ := extension 8 k (2*k+1)
  exact ⟨y,(cylinder y 8 k).mp a,by rw [show 3*k+1 = k+(2*k+1) by omega,b]; omega⟩

#print axioms transfer
#print axioms shift
#print axioms oddFactor
#print axioms digit
#print axioms cylinder
#print axioms lift
#print axioms realizes
#print axioms score_eq
#print axioms extension
#print axioms obstruction
end Parity31
