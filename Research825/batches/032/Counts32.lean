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

/-! Prefix counts, sparse checks and exact run obstructions for Antihydra. -/
namespace Counts32

def positions (a : Nat → Nat) (r n : Nat) : List Nat :=
  (List.range n).filter fun i => a i % 2 == r

def count (a : Nat → Nat) (r n : Nat) : Nat := (positions a r n).length

def balance (a : Nat → Nat) (n : Nat) : Int :=
  2 * (count a 0 n : Int) - count a 1 n

def Step (a : Nat → Nat) (b : Nat → Int) : Prop :=
  ∀ n, b (n+1) = if a n % 2 = 0 then b n + 2 else b n - 1

theorem faithful (a : Nat → Nat) (r n : Nat) :
    (positions a r n).Nodup ∧ ∀ i, i ∈ positions a r n ↔ i < n ∧ a i % 2 = r := by
  exact ⟨List.Pairwise.filter _ (List.nodup_range n), by simp [positions]⟩

theorem next (a : Nat → Nat) (r n : Nat) :
    count a r (n+1) = count a r n + if a n % 2 = r then 1 else 0 := by
  by_cases e : a n % 2 = r <;> simp [count, positions, List.range_succ, e]

theorem partition (a : Nat → Nat) (n : Nat) : count a 0 n + count a 1 n = n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [next, next]
    split <;> split <;> omega

theorem balanceStep (a : Nat → Nat) : Step a (balance a) := by
  intro n
  unfold balance
  rw [next, next]
  split <;> split <;> omega

theorem exactBalance (a : Nat → Nat) (b : Nat → Int)
    (b0 : b 0 = 0) (bs : Step a b) (n : Nat) : b n = balance a n := by
  induction n with
  | zero => exact b0
  | succ n ih => rw [bs n, ih, balanceStep a n]

theorem pointwise (a : Nat → Nat) (b : Nat → Int)
    (b0 : b 0 = 0) (bs : Step a b) (n : Nat) :
    0 ≤ b n ↔ count a 1 n ≤ 2 * count a 0 n := by
  rw [exactBalance a b b0 bs n]
  unfold balance
  omega

theorem indexed :
    (∀ a : Nat → Nat, ∀ b : Nat → Int, a 0 = 8 → (∀ n, a (n+1) = 3*a n/2) →
      b 0 = 0 → Step a b → ∀ n, 0 ≤ b n) ↔
    (∀ a : Nat → Nat, a 0 = 8 → (∀ n, a (n+1) = 3*a n/2) →
      ∀ n, count a 1 n ≤ 2 * count a 0 n) := by
  constructor
  · intro h a h0 hr n
    exact (pointwise a (balance a) rfl (balanceStep a) n).mp
      (h a (balance a) h0 hr rfl (balanceStep a) n)
  · intro h a b h0 hr b0 bs n
    exact (pointwise a b b0 bs n).mpr (h a h0 hr n)

theorem sparse (a : Nat → Nat) :
    (∀ n, count a 1 n ≤ 2 * count a 0 n) ↔ ∀ k, k < count a 0 (3*k+1) := by
  constructor
  · intro h k
    have := partition a (3*k+1)
    specialize h (3*k+1)
    omega
  · intro h n
    have e := partition a n
    cases n with
    | zero => omega
    | succ m =>
      specialize h (m/3)
      have incr (i : Nat) : count a 0 i ≤ count a 0 (i+1) := by rw [next]; omega
      generalize hq : m/3 = q at *
      have u := incr (3*q+1)
      have v := incr (3*q+2)
      change count a 0 (3*q+1) ≤ count a 0 (3*q+2) at u
      change count a 0 (3*q+2) ≤ count a 0 (3*q+3) at v
      have g : m+1 = 3*q+1 ∨ m+1 = 3*q+2 ∨ m+1 = 3*q+3 := by omega
      rcases g with w | w | w <;> rw [w] at e ⊢ <;> omega

theorem cancelThree (n x : Nat) : 2^n ∣ 3*x ↔ 2^n ∣ x := by
  induction n generalizing x with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ']
    constructor
    · intro h
      obtain ⟨t,ht⟩ := h
      rw [Nat.mul_assoc] at ht
      have q : x = 2 * (x/2) := by omega
      have d : 2^n ∣ 3*(x/2) := ⟨t, by omega⟩
      obtain ⟨r,hr⟩ := (ih _).mp d
      exact ⟨r, by rw [Nat.mul_assoc, ← hr, ← q]⟩
    · rintro ⟨t,ht⟩
      exact ⟨3*t, by rw [ht, Nat.mul_left_comm]⟩

theorem oddShift (x k : Nat) (h : x % 2 ≠ 0) :
    2^(k+1) ∣ x-1 ↔ 2^k ∣ 3*x/2-1 := by
  have w : 3*(x-1) = 2*(3*x/2-1) := by omega
  rw [← cancelThree, Nat.pow_succ', w]
  constructor
  · exact Nat.dvd_of_mul_dvd_mul_left (by decide)
  · rintro ⟨r,hr⟩
    exact ⟨r, by rw [Nat.mul_assoc,hr]⟩

theorem exhaust (a : Nat → Nat) (b : Nat → Int)
    (ar : ∀ n, a (n+1) = 3*a n/2) (bs : Step a b) (k n : Nat)
    (pos : 0 < a n) (h : 2^k ∣ a n - 1) : b (n+k) = b n - k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    rw [show n+(k+1) = n+1+k by omega]
    have odd : a n % 2 ≠ 0 := by
      rw [Nat.pow_succ'] at h
      obtain ⟨t,ht⟩ := h
      rw [Nat.mul_assoc] at ht
      omega
    have d := (oddShift _ _ odd).mp h
    rw [← ar n] at d
    rw [ih (n+1) (by rw [ar]; omega) d, bs n, if_neg odd]
    omega

theorem runs (a : Nat → Nat) (b : Nat → Int) (a0 : a 0 = 8)
    (ar : ∀ n, a (n+1) = 3*a n/2) (b0 : b 0 = 0) (bs : Step a b) :
    (∀ n, count a 1 n ≤ 2 * count a 0 n) ↔
    ∀ m, a m % 2 = 0 → 0 ≤ b m → ¬ 2^((b m).toNat + 3) ∣ a (m+1) - 1 := by
  have pos (i : Nat) : 0 < a i := by
    induction i with
    | zero => omega
    | succ i ih => rw [ar]; omega
  simp only [← pointwise a b b0 bs]
  constructor
  · intro h m hm hp hd
    have hh := exhaust a b ar bs _ _ (pos _) hd
    rw [bs m, if_pos hm] at hh
    specialize h (m+1 + ((b m).toNat + 3))
    omega
  · intro h n
    suffices 0 ≤ b n ∧ ¬ 2^((b n).toNat + 1) ∣ a n - 1 from this.1
    induction n with
    | zero => rw [b0,a0]; decide
    | succ m ih =>
      obtain ⟨hp,hd⟩ := ih
      rw [bs m]
      split
      · rename_i e
        rw [show (b m+2).toNat + 1 = (b m).toNat + 3 by omega]
        exact ⟨by omega, h m e hp⟩
      · rename_i e
        have hg : 1 ≤ b m := by
          apply Classical.byContradiction
          intro fs
          rw [show (b m).toNat = 0 by omega] at hd
          simp only [Nat.zero_add,Nat.pow_one] at hd
          omega
        rw [show (b m-1).toNat + 1 = (b m).toNat by omega, ar m]
        exact ⟨by omega, fun q => hd ((oddShift _ _ e).mpr q)⟩

#print axioms faithful
#print axioms next
#print axioms partition
#print axioms balanceStep
#print axioms exactBalance
#print axioms pointwise
#print axioms indexed
#print axioms sparse
#print axioms cancelThree
#print axioms oddShift
#print axioms exhaust
#print axioms runs
end Counts32
