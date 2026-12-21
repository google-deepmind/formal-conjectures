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

/-! Hit counts in a pencil and a projective plane. -/
namespace Pencil18

def hits (R : List Nat) : Nat := (R.filter (fun x => x != 0)).length

def squares (R : List Nat) : Nat := (R.map fun x => x*x).sum

theorem hits_le (R : List Nat) : hits R ≤ R.sum := by
  induction R with
  | nil => simp [hits]
  | cons x R ih =>
    unfold hits at *
    by_cases h : x = 0
    · simpa [h] using ih
    · simp [h]; omega

theorem secant {x K : Nat} (hx : 1 ≤ x) (hk : x ≤ K) :
    x*x + K ≤ (K+1)*x := by
  have cmp := Nat.mul_le_mul_right (x-1) hk
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib, Nat.mul_one, Nat.mul_one] at cmp
  have := Nat.mul_le_mul_left K hx
  rw [Nat.mul_one] at this
  rw [Nat.succ_mul]
  omega

theorem capped (R : List Nat) (K : Nat) (h : ∀ x ∈ R, x ≤ K) :
    squares R + K * hits R ≤ (K+1)*R.sum := by
  induction R with
  | nil => simp [squares, hits]
  | cons x R ih =>
    have step := ih fun y hy => h y (List.mem_cons.mpr (.inr hy))
    unfold squares hits at *
    by_cases hx : x = 0
    · simpa [hx] using step
    · have sx := secant (Nat.pos_of_ne_zero hx) (h x (by simp))
      simp [hx, Nat.mul_succ, Nat.mul_add (K+1)]
      omega

theorem plane_bound (R : List Nat) (m p t K : Nat)
    (miss : m ≤ hits R) (cap : ∀ x ∈ R, x ≤ K)
    (first : R.sum = (p+1)*t) (second : squares R = t*(t+p)) :
    K*m + t*(t-1) ≤ K*((p+1)*t) := by
  have h := capped R K cap
  rw [second, first, Nat.succ_mul K] at h
  have le := Nat.mul_le_mul_left K miss
  rw [Nat.mul_sub_left_distrib, Nat.mul_one]
  rw [Nat.mul_add t, Nat.mul_comm t p, Nat.succ_mul p] at h
  rw [Nat.succ_mul p]
  have km := Nat.mul_le_mul_left K (Nat.le_trans miss (hits_le R))
  rw [first, Nat.succ_mul p] at km
  omega

theorem moment (p t : Nat) :
    (p+1)*t*((p+1)*t) + p*t*(p*p+p+1) + (p*p+p+1)*t =
      (p+1)*t*(p*p+p+1) + p*t*t + (p*p+p+1)*(t*t) := by
  simp only [Nat.mul_add, Nat.add_mul, Nat.one_mul, Nat.mul_one, Nat.mul_assoc,
    Nat.mul_left_comm, Nat.mul_comm]
  omega

theorem slack (p t v : Nat) (hv : v = p*p+p+1) :
    (p+1)*t*(v-(p+1)*t) ≤ p*t*(v-t) := by
  have eq := moment p t
  rw [← hv] at eq
  have le : t ≤ t*t := by
    cases t with
    | zero => exact Nat.zero_le _
    | succ y => rw [Nat.mul_succ]; omega
  have := Nat.mul_le_mul_left v le
  rw [Nat.mul_sub_left_distrib, Nat.mul_sub_left_distrib]
  omega

theorem centered (R : List Nat) (m p t v : Nat) (hv : v = p*p+p+1)
    (miss : m ≤ hits R) (first : R.sum = (p+1)*t) :
    m*((v-(p+1)*t)^2) ≤ (v-m)*(p*t*(v-t)) := by
  have le := Nat.le_trans miss (hits_le R)
  rw [first] at le
  let d := v-(p+1)*t
  have dl : d ≤ v-m := Nat.sub_le_sub_left le v
  have ml := Nat.le_trans (Nat.mul_le_mul_right d le) (slack p t v hv)
  rw [Nat.pow_two, ← Nat.mul_assoc, Nat.mul_comm (m*d) d]
  exact Nat.mul_le_mul dl ml

#print axioms hits_le
#print axioms secant
#print axioms capped
#print axioms plane_bound
#print axioms moment
#print axioms slack
#print axioms centered
end Pencil18
