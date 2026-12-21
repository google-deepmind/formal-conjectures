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
namespace Reverse70

-- Least significant digit first, matching Nat.ofDigits 10.
def value : List Nat → Nat
  | [] => 0
  | d :: ds => d + 10 * value ds

def Prime (p : Nat) := 1 < p ∧ ∀ d, 1 < d → d < p → p%d ≠ 0

def Pair (ds : List Nat) :=
  Prime (value ds) ∧ Prime (value ds.reverse) ∧ value ds.reverse ≠ value ds

theorem snoc (ds : List Nat) (d : Nat) :
    value (ds ++ [d]) = value ds + 10^ds.length*d := by
  induction ds with
  | nil => simp [value]
  | cons a xs ih =>
    rw [List.cons_append,value,ih,value,List.length_cons,Nat.pow_succ,Nat.mul_add,
      Nat.add_assoc,Nat.mul_comm (10^xs.length) 10,Nat.mul_assoc]

theorem alternating (k d : Nat) :
    (k%2=0 → (10^k*d)%99 = d%99) ∧
    (k%2=1 → (10^k*d)%99 = (10*d)%99) := by
  induction k generalizing d with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ,Nat.mul_assoc]
    have := ih (10*d)
    omega

theorem mirror (ds : List Nat) :
    (ds.length%2=1 → value ds.reverse%99 = value ds%99) ∧
    (ds.length%2=0 → value ds.reverse%99 = (10*value ds)%99) := by
  induction ds with
  | nil => simp [value]
  | cons d xs ih =>
    rw [List.length_cons,List.reverse_cons,snoc,List.length_reverse,value]
    have := alternating xs.length d
    omega

theorem positive (ds : List Nat) (v : Nat) (hv : 0 < v) : 0 < value (ds ++ [v]) := by
  induction ds with
  | nil => simp [value,hv]
  | cons d xs ih =>
    rw [List.cons_append,value]
    omega

theorem ends (u v : Nat) (ds : List Nat) (hu : u < 10) (hv : 0 < v)
    (h : Prime (value (u :: (ds ++ [v])))) :
    10 ≤ value (u :: (ds ++ [v])) ∧ (u=1 ∨ u=3 ∨ u=7 ∨ u=9) := by
  have t := positive ds v hv
  rw [value] at *
  have a := h.2 2 (by decide) (by omega)
  have b := h.2 5 (by decide) (by omega)
  omega

theorem lift (p q : Nat) (u : p%2 = q%2) (v : p%99 = q%99) :
    p%198 = q%198 := by
  let a := p%198
  let b := q%198
  have ha : a < 198 := Nat.mod_lt p (by decide)
  have hb : b < 198 := Nat.mod_lt q (by decide)
  have h : a%99=b%99 := by
    change p%(99*2)%99 = q%(99*2)%99
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,v]
  have g : a%2=b%2 := by
    change p%(2*99)%2 = q%(2*99)%2
    rw [Nat.mod_mul_right_mod,Nat.mod_mul_right_mod,u]
  clear u v
  change a=b
  have cut : ∀ z : Nat, z < 198 → z%99 = if z < 99 then z else z-99 := by
    intro z hz
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
  rw [cut a ha, cut b hb] at h
  split at h <;> split at h <;> omega

theorem sharpen (ds : List Nat) (h : Pair ds) (hp : 10 ≤ value ds)
    (hr : 10 ≤ value ds.reverse) :
    (ds.length%2=1 → value ds.reverse%198 = value ds%198) ∧
    (ds.length%2=0 → value ds.reverse%198 = (109*value ds)%198) := by
  have u := h.1.2 2 (by decide) (by omega)
  have v := h.2.1.2 2 (by decide) (by omega)
  constructor
  · intro j
    exact lift _ _ (by omega) ((mirror ds).1 j)
  · intro j
    apply lift
    · omega
    · rw [(mirror ds).2 j, show 109*value ds = 10*value ds + 99*value ds by omega,
        Nat.add_mul_mod_self_left]

#print axioms snoc
#print axioms alternating
#print axioms mirror
#print axioms positive
#print axioms ends
#print axioms lift
#print axioms sharpen
end Reverse70
