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

/-! Mixed radix factorization of toroidal placements. -/
namespace Torus24

def Distinct (n : Nat) (f : Nat → Int) : Prop :=
  ∀ i j : Nat, i < n → j < n → (n : Int) ∣ f i - f j → i = j

def Blocks (m n : Nat) (g : Nat → Nat → Int) : Prop :=
  ∀ i j a b : Nat, i < m → j < m → a < n → b < n →
    (m : Int) * n ∣ g i a - g j b → i = j ∧ a = b

theorem capacity (f : Nat → Nat) (k : Nat) (B : List Nat)
    (hi : ∀ i j, i < k → j < k → f i = f j → i = j)
    (hB : ∀ i, i < k → f i ∈ B) : k ≤ B.length := by
  induction k generalizing B with
  | zero => omega
  | succ k ih =>
    have h := hB k (by omega)
    have step := ih (B.erase (f k)) (fun i j a b => hi i j (by omega) (by omega))
      (fun i a => (List.mem_erase_of_ne (show f i ≠ f k from
        fun e => by have := hi i k (by omega) (by omega) e; omega)).mpr (hB i (by omega)))
    rw [List.length_erase_of_mem h] at step
    have := List.length_pos_of_mem h
    omega

theorem reaches {n : Nat} {f : Nat → Int} (hn : 0 < n) (h : Distinct n f)
    (t : Int) : ∃ i, i < n ∧ (n : Int) ∣ f i - t := by
  let g := fun i => (f i % (n : Int)).toNat
  have pos : (0 : Int) < n := by omega
  have eq : ∀ i, (g i : Int) = f i % (n : Int) := fun i =>
    Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hi : ∀ i j, i < n → j < n → g i = g j → i = j := by
    intro i j a b e
    apply h i j a b
    rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
      ← eq i, ← eq j, e]
  let x := (t % (n : Int)).toNat
  have ex : (x : Int) = t % (n : Int) := Int.toNat_of_nonneg (Int.emod_nonneg _ (by omega))
  have hx : x ∈ List.range n := List.mem_range.mpr (by
    have := Int.emod_lt_of_pos t pos
    omega)
  apply Classical.byContradiction
  intro bad
  have lt := capacity g n ((List.range n).erase x) hi (by
    intro i a
    apply (List.mem_erase_of_ne (show g i ≠ x from ?_)).mpr
    · apply List.mem_range.mpr
      have := Int.emod_lt_of_pos (f i) pos
      have := eq i
      omega
    · intro e
      apply bad
      refine ⟨i, a, ?_⟩
      rw [Int.dvd_iff_emod_eq_zero, ← Int.emod_eq_emod_iff_emod_sub_eq_zero,
        ← eq i, ← ex, e])
  rw [List.length_erase_of_mem hx, List.length_range] at lt
  omega

theorem lift {m n : Nat} (hm : 0 < m) (g : Nat → Int) (f : Nat → Nat → Int)
    (low : Distinct m g) (high : ∀ i, i < m → Distinct n (f i)) :
    Blocks m n (fun i a => g i + m * f i a) := by
  intro i j a b u v x y e
  dsimp only at e
  have h := Int.dvd_trans (Int.dvd_mul_right (m : Int) n) e
  have t := Int.dvd_sub h (Int.dvd_sub (Int.dvd_mul_right (m : Int) (f i a))
    (Int.dvd_mul_right (m : Int) (f j b)))
  have l : i = j := low i j u v (by
    obtain ⟨z,hz⟩ := t
    refine ⟨z, ?_⟩
    omega)
  subst j
  refine ⟨rfl, high i u a b x y ?_⟩
  obtain ⟨w, hw⟩ := e
  refine ⟨w, Int.eq_of_mul_eq_mul_left (show (m : Int) ≠ 0 by omega) ?_⟩
  rw [Int.mul_sub, ← Int.mul_assoc]
  omega

theorem fibre {m n : Nat} (g : Nat → Int) (f : Nat → Nat → Int)
    (h : Blocks m n (fun i a => g i + m * f i a)) (i : Nat) (hi : i < m) :
    Distinct n (f i) := by
  intro a b x y e
  apply (h i i a b hi hi x y ?_).2
  obtain ⟨w, hw⟩ := e
  refine ⟨w, ?_⟩
  rw [Int.mul_assoc, ← hw, Int.mul_sub]
  dsimp only
  omega

theorem base {m n : Nat} (hn : 0 < n) (g : Nat → Int) (f : Nat → Nat → Int)
    (h : Blocks m n (fun i a => g i + m * f i a)) : Distinct m g := by
  intro i j x y e
  obtain ⟨w, hw⟩ := e
  obtain ⟨b,hb,z,hz⟩ := reaches hn (fibre g f h j y) (f i 0 + w)
  apply (h i j 0 b x y hn hb ?_).1
  refine ⟨-z, ?_⟩
  rw [Int.mul_neg, Int.mul_assoc, ← hz, Int.mul_sub, Int.mul_add]
  dsimp only
  omega

def torus (m : Nat) (p : Nat → Int) : Prop :=
  ∀ s : Int, -1 ≤ s → s ≤ 1 → Distinct m (fun i => p i + s * i)

def board (m n : Nat) (p : Nat → Int) (q : Nat → Nat → Int) : Prop :=
  ∀ s : Int, -1 ≤ s → s ≤ 1 → Blocks m n
    (fun i a => (p i + m * q i a) + s * (i + (m : Int) * a))

theorem factor {m n : Nat} (hm : 0 < m) (hn : 0 < n)
    (p : Nat → Int) (q : Nat → Nat → Int) :
    board m n p q ↔ torus m p ∧ ∀ i, i < m → torus n (q i) := by
  have eq (s : Int) :
      (fun (i a : Nat) => (p i + m * q i a) + s * (i + (m : Int) * a)) =
      (fun (i a : Nat) => (p i + s * i) + m * (q i a + s * a)) := by
    funext i a
    rw [Int.mul_add, Int.mul_add, ← Int.mul_assoc s, Int.mul_comm s (m : Int),
      Int.mul_assoc]
    omega
  unfold board
  simp only [eq]
  constructor
  · intro h
    exact ⟨fun s u v => base hn _ _ (h s u v),
      fun i hi s u v => fibre _ _ (h s u v) i hi⟩
  · rintro ⟨l,r⟩ s u v
    exact lift hm _ _ (l s u v) (fun i hi => r i hi s u v)

#print axioms capacity
#print axioms reaches
#print axioms lift
#print axioms fibre
#print axioms base
#print axioms factor
end Torus24
