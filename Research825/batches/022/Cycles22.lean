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

/-! Adjacent cycle-subset events conditioned on the number of fixed points. -/
namespace Cycles22

def hits : List Nat → Nat → Bool
  | [], t => decide (t = 0)
  | j :: L, t => hits L t || (decide (j ≤ t) && hits L (t - j))

theorem spec (L : List Nat) (t : Nat) :
    hits L t = true ↔ ∃ U : List Nat, U.Sublist L ∧ U.sum = t := by
  induction L generalizing t with
  | nil =>
    simp [hits, eq_comm]
  | cons j L ih =>
    simp only [hits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih]
    constructor
    · rintro (⟨U, h, e⟩ | ⟨le, U, h, e⟩)
      · exact ⟨U, h.cons j, e⟩
      · exact ⟨j :: U, h.cons₂ j, by rw [List.sum_cons]; omega⟩
    · rintro ⟨U, h, e⟩
      cases h with
      | cons _ u => exact Or.inl ⟨_, u, e⟩
      | cons₂ _ u =>
        rw [List.sum_cons] at e
        exact Or.inr ⟨by omega, _, u, by omega⟩

theorem zero (L : List Nat) : hits L 0 = true := by
  rw [spec]
  exact ⟨[], List.nil_sublist _, rfl⟩

def gap (L : List Nat) : Nat → Nat
  | 0 => 0
  | k+1 => if hits L (k+1) then 0 else gap L k + 1

theorem gap_le (L : List Nat) (k : Nat) : gap L k ≤ k := by
  induction k with
  | zero => exact Nat.le_refl _
  | succ k h => rw [gap]; split <;> omega

theorem gap_spec (L : List Nat) (k : Nat) : gap L k = 0 ↔ hits L k = true := by
  cases k with
  | zero => simp [gap, zero]
  | succ k => simp [gap]

def units (L : List Nat) : Nat → List Nat
  | 0 => L
  | m+1 => 1 :: units L m

theorem threshold (L : List Nat) (m k : Nat) :
    hits (units L m) k = true ↔ gap L k ≤ m := by
  induction m generalizing k with
  | zero => simp [units, gap_spec]
  | succ m ih =>
    cases k with
    | zero => simp [zero, gap]
    | succ k =>
      rw [units, hits, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, ih, ih]
      rw [Nat.add_sub_cancel, gap]
      split <;> omega

theorem loss (L : List Nat) (m k : Nat) :
    (hits (units L m) k = true ∧ hits (units L m) (k+1) ≠ true) ↔
      hits L (k+1) ≠ true ∧ m = gap L k := by
  simp only [ne_eq, threshold, gap]
  split <;> simp_all <;> omega

theorem gain (L : List Nat) (m k : Nat) :
    (hits (units L m) k ≠ true ∧ hits (units L m) (k+1) = true) ↔
      hits L (k+1) = true ∧ m < gap L k := by
  simp only [ne_eq, threshold, gap]
  split <;> simp_all <;> omega

def partialSum (w : Nat → Int) : Nat → Int
  | 0 => 0
  | n+1 => partialSum w n + w n

def mass (L : List Nat) (w : Nat → Int) (k : Nat) : Nat → Int
  | 0 => 0
  | M+1 => mass L w k M + if hits (units L M) k then w M else 0

theorem tail (L : List Nat) (w : Nat → Int) (k M : Nat) :
    mass L w k M = partialSum w M - partialSum w (min M (gap L k)) := by
  induction M with
  | zero => simp [mass, partialSum]
  | succ M ih =>
    simp only [mass, ih, partialSum, threshold]
    split
    · rw [Nat.min_eq_right (by omega), Nat.min_eq_right (by omega)]
      omega
    · rw [Nat.min_eq_left (by omega), Nat.min_eq_left (by omega), partialSum]
      omega

theorem difference (L : List Nat) (w : Nat → Int) (k M : Nat) (h : k < M) :
    mass L w k M - mass L w (k+1) M =
      if hits L (k+1) then -partialSum w (gap L k) else w (gap L k) := by
  rw [tail, tail, Nat.min_eq_right (Nat.le_trans (gap_le L k) (by omega)),
    Nat.min_eq_right (Nat.le_trans (gap_le L (k+1)) h), gap]
  split <;> rw [partialSum] <;> omega

#print axioms spec
#print axioms zero
#print axioms gap_le
#print axioms gap_spec
#print axioms threshold
#print axioms loss
#print axioms gain
#print axioms tail
#print axioms difference

end Cycles22
