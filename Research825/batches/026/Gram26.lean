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

/-! Gaussian integer obstructions for constant squared overlap 1/57. -/
namespace Gram26

theorem squares (x : Int) :
    (x*x % 3 = 0 ∧ x % 3 = 0) ∨ x*x % 3 = 1 := by
  rw [Int.mul_emod]
  have h : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
  rcases h with a | a | a <;> rw [a] <;> decide

theorem divide (x y : Int) (h : 19 * (x*x + y*y) % 3 = 0) :
    3 ∣ x ∧ 3 ∣ y := by
  have := squares x
  have := squares y
  rw [Int.dvd_iff_emod_eq_zero, Int.dvd_iff_emod_eq_zero]
  omega

theorem scale (x : Int) : (3*x)*(3*x) = 9*(x*x) := by
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  rfl

theorem descent (n : Nat) (x y z : Int) (hn : z.natAbs = n)
    (e : 57 * (x*x+y*y) = z*z) : z = 0 := by
  induction n using Nat.strongRecOn generalizing x y z with
  | ind n ih =>
    by_cases zero : z = 0
    · exact zero
    · have h := squares z
      obtain ⟨w, hw⟩ : 3 ∣ z := Int.dvd_of_emod_eq_zero (by omega)
      subst z
      rw [scale] at e
      obtain ⟨⟨a, ha⟩, ⟨b, hb⟩⟩ := divide x y (by omega)
      subst x y
      rw [scale, scale] at e
      have l : w.natAbs < n := by omega
      have := ih w.natAbs l a b w rfl (by omega)
      omega

def norm (u : Int × Int) := u.1*u.1 + u.2*u.2
def product (u v : Int × Int) : Int × Int :=
  (u.1*v.1 - u.2*v.2, u.1*v.2 + u.2*v.1)

theorem norm_product (u v : Int × Int) :
    norm (product u v) = norm u * norm v := by
  simp only [norm, product, Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
  simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  omega

theorem twist (u : Int × Int) : norm (57*u.1,57*u.2) = 57 * (57 * norm u) := by
  simp only [norm, Int.add_mul, Int.mul_add, Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]

theorem triangle (u v w : Int × Int) (a b c : Int)
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (e : 57 * norm u = a*b) (f : 57 * norm v = b*c)
    (g : 57 * norm w = c*a) : False := by
  let z := product (product u v) w
  have eq : 57 * norm (57*z.1,57*z.2) = (a*b*c)*(a*b*c) := by
    rw [twist]
    unfold z
    rw [norm_product, norm_product]
    calc
      _ = (57 * norm u)*(57 * norm v)*(57 * norm w) := by
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
      _ = _ := by
        rw [e, f, g]
        simp only [Int.mul_assoc, Int.mul_left_comm, Int.mul_comm]
  have h := descent _ (57*z.1) (57*z.2) (a*b*c) rfl eq
  have := Int.mul_pos (Int.mul_pos ha hb) hc
  omega

def total (x : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => total x n + x n

def gram (x : Nat → Int) (i : Nat) := 56 * x i + total x 3136

theorem row_sums (x : Nat → Int) (n : Nat) :
    total (gram x) n = 56 * total x n + n * total x 3136 := by
  induction n with
  | zero => rw [total, total, Int.natCast_zero, Int.zero_mul]; rfl
  | succ n ih =>
    rw [total, total.eq_2 x n, ih, Int.ofNat_add, Int.natCast_one, Int.add_mul, Int.one_mul]
    unfold gram
    omega

theorem reconstruct (x : Nat → Int) (i : Nat) :
    3192 * gram x i - total (gram x) 3136 = 178752 * x i := by
  rw [row_sums]
  change 3192 * gram x i - (56 * total x 3136 + (3136 : Int) * total x 3136) = _
  unfold gram
  omega

theorem unique (x y : Nat → Int) (h : ∀ i, i < 3136 → gram x i = gram y i) :
    ∀ i, i < 3136 → x i = y i := by
  have t (n : Nat) (hn : n ≤ 3136) : total (gram x) n = total (gram y) n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [total, total, ih (by omega), h n (by omega)]
  intro i hi
  have rx := reconstruct x i
  rw [h i hi, t 3136 (by omega)] at rx
  have ry := reconstruct y i
  omega

#print axioms row_sums
#print axioms reconstruct
#print axioms unique
#print axioms squares
#print axioms divide
#print axioms scale
#print axioms descent
#print axioms norm_product
#print axioms twist
#print axioms triangle

end Gram26
