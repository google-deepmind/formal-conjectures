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

/-! From the no-four-collinear case of Green 69 to the ten-point conclusion. -/
namespace Transfer19
variable {α : Type} [DecidableEq α]

def meets (S r : List α) : Bool := S.any (fun x => decide (x ∈ r))

def count (S : List α) (R : List (List α)) := (R.filter (meets S)).length

theorem union (x : α) (S : List α) (R : List (List α)) :
    count (x :: S) R ≤ count [x] R + count S R := by
  induction R with
  | nil => simp [count]
  | cons r R ih =>
    unfold count at *
    by_cases h : x ∈ r <;> cases a : meets S r <;>
      simp only [meets] at a <;> simp [meets, h, a] <;> omega

theorem avoid (R : List (List α)) (n : Nat)
    (degree : ∀ x, 2 * count [x] R ≤ n) (S : List α)
    (many : S.length * n < 2 * R.length) :
    ∃ r ∈ R, meets S r = false := by
  have cap : 2 * count S R ≤ S.length * n := by
    clear many
    induction S with
    | nil =>
      have h : R.filter (meets []) = [] :=
        List.filter_eq_nil_iff.mpr (by simp [meets])
      simp [count, h]
    | cons x S ih =>
      have := union x S R
      have := degree x
      rw [List.length_cons, Nat.succ_mul S.length]
      omega
  have lt : (R.filter (meets S)).length < R.length := by
    unfold count at cap
    omega
  obtain ⟨r, hr, h⟩ := List.length_filter_lt_length_iff_exists.mp lt
  exact ⟨r, hr, by simpa using h⟩

def ordered (R : List (List α)) : Nat :=
  (R.map fun r => r.length * (r.length - 1)).sum

omit [DecidableEq α] in
theorem six (R : List (List α)) (large : ∀ r ∈ R, 3 ≤ r.length) :
    6 * R.length ≤ ordered R := by
  induction R with
  | nil => simp [ordered]
  | cons r R ih =>
    have step := ih fun q hq => large q (List.mem_cons.mpr (.inr hq))
    have hr := large r (by simp)
    have h : 3 * 2 ≤ r.length * (r.length - 1) :=
      Nat.mul_le_mul hr (by omega)
    unfold ordered at *
    rw [List.length_cons, Nat.mul_succ, List.map_cons, List.sum_cons]
    omega

structure Data (α : Type) [DecidableEq α] where
  n : Nat
  rows : List (List α)
  large : ∀ r ∈ rows, 3 ≤ r.length
  degree : ∀ x, 2 * count [x] rows ≤ n
  cubic : Nat → Prop
  restrict : ∀ s, cubic s → 10 ≤ s → cubic 10
  product : ∀ q ∈ rows, ∀ r ∈ rows, ∀ u ∈ rows, 4 ≤ q.length →
    meets (q.take 4) r = false → meets (q.take 4 ++ r.take 3) u = false → cubic 10

theorem packing (A : Data α) (dense : 7*A.n < 2*A.rows.length)
    (q : List α) (hq : q ∈ A.rows) (four : 4 ≤ q.length) :
    A.cubic 10 := by
  have fq : (q.take 4).length = 4 := by rw [List.length_take, Nat.min_eq_left four]
  obtain ⟨r, hr, havoid⟩ := avoid A.rows A.n A.degree (q.take 4) (by rw [fq]; omega)
  obtain ⟨u, hu, hboth⟩ := avoid A.rows A.n A.degree (q.take 4 ++ r.take 3)
    (by rw [List.length_append, fq, List.length_take, Nat.min_eq_left (A.large r hr)]
        exact dense)
  exact A.product q hq r hr u hu four havoid hboth

theorem threshold (n m D : Nat) (size : 7*D < 2*n) (density : n*n ≤ D*m) :
    7*n < 2*m := by
  have pos : 0 < n := by omega
  have step := Nat.mul_lt_mul_of_pos_right size pos
  rw [Nat.mul_assoc, Nat.mul_assoc] at step
  have h := Nat.mul_le_mul_left 2 density
  have comp : 7*(D*n) < 2*(D*m) := by omega
  rw [Nat.mul_left_comm 7 D, Nat.mul_left_comm 2 D] at comp
  exact Nat.lt_of_mul_lt_mul_left comp

def GreenThree (α : Type) [DecidableEq α] (family : Data α → Prop) : Prop :=
  ∀ D : Nat, 0 < D → ∃ L : Nat, 0 < L ∧ ∀ A : Data α, family A →
    (∀ r ∈ A.rows, r.length ≤ 3) → 6*(A.n*A.n) ≤ D*(ordered A.rows) →
    ∃ s, A.n ≤ L*s ∧ A.cubic s

theorem transfer (family : Data α → Prop) (h : GreenThree α family)
    (D : Nat) (pos : 0 < D) :
    ∃ n₀ : Nat, ∀ A : Data α, family A → n₀ < A.n →
      A.n*A.n ≤ D*A.rows.length → A.cubic 10 := by
  obtain ⟨L, _, green⟩ := h D pos
  refine ⟨max (7*D/2) (9*L), ?_⟩
  intro A ha size density
  have dense := threshold A.n A.rows.length D (by omega) density
  by_cases thin : ∀ r ∈ A.rows, r.length ≤ 3
  · have hpair := Nat.mul_le_mul_left 6 density
    rw [Nat.mul_left_comm 6 D] at hpair
    obtain ⟨s, hs, hc⟩ := green A ha thin
      (Nat.le_trans hpair (Nat.mul_le_mul_left D (six A.rows A.large)))
    apply A.restrict s hc
    by_cases hsmall : s ≤ 9
    · have h' := Nat.mul_le_mul_left L hsmall
      rw [Nat.mul_comm L 9] at h'
      omega
    · omega
  · apply Classical.byContradiction
    intro hn
    apply thin
    intro q hq
    have hlt : ¬4 ≤ q.length := fun hf => hn (packing A dense q hq hf)
    omega

#print axioms union
#print axioms avoid
#print axioms six
#print axioms packing
#print axioms threshold
#print axioms transfer
end Transfer19
