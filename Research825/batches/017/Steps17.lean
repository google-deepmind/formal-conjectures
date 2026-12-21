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

/-! Integer supersaturation for lists of induced graphs, applied to square differences. -/
namespace Steps17
variable {α : Type}

def Cap (R : α → α → Bool) (L : List α) (D : Nat) : Prop :=
  ∀ S : List α, (∀ a ∈ S, a ∈ L) → S.Pairwise (fun a b => R a b = false) → S.length ≤ D

def degree (R : α → α → Bool) (L : List α) (a : α) : Nat :=
  (L.filter (R a)).length

def cost (R : α → α → Bool) (L : List α) : Nat :=
  (L.map (degree R L)).sum

theorem tangent (t d : Nat) :
    (2*t+1)*d ≤ d*d + t*(t+1) := by
  by_cases h : d ≤ t
  · obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h
    subst t
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm k d,
      Nat.mul_assoc]
    omega
  · have h' : t+1 ≤ d := by omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le h'
    subst d
    simp only [Nat.add_mul, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.mul_comm k t,
      Nat.mul_assoc]
    omega

theorem minimum (f : α → Nat) (L : List α) (ne : L ≠ []) :
    ∃ a ∈ L, ∀ b ∈ L, f a ≤ f b := by
  induction L with
  | nil => contradiction
  | cons x xs ih =>
    by_cases h : xs = []
    · subst xs
      exact ⟨x, by simp, by simp⟩
    obtain ⟨a, ha, he⟩ := ih h
    by_cases le : f x ≤ f a
    · refine ⟨x, by simp, ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · exact Nat.le_refl _
      exact Nat.le_trans le (he b hb)
    · refine ⟨a, List.mem_cons.mpr (.inr ha), ?_⟩
      intro b hb
      rcases List.mem_cons.mp hb with rfl | hb
      · omega
      exact he b hb

theorem parts (p : α → Bool) (L : List α) :
    (L.filter p).length + (L.filter fun a => !(p a)).length = L.length := by
  induction L with
  | nil => rfl
  | cons a xs ih =>
    cases h : p a <;> simp [h] <;> omega

theorem charge (f g : α → Nat) (p : α → Bool) (d : Nat) (L : List α)
    (lo : ∀ a ∈ L, d ≤ f a) (mono : ∀ a, g a ≤ f a) :
    d * (L.filter p).length + ((L.filter fun a => !(p a)).map g).sum ≤
      (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a xs ih =>
    have step := ih fun b hb => lo b (List.mem_cons.mpr (.inr hb))
    have ha := lo a (by simp)
    have hm := mono a
    cases h : p a <;> simp [h, Nat.mul_succ] <;> omega

theorem supersaturation (R : α → α → Bool) (t D : Nat) (L : List α)
    (h : Cap R L D) :
    (2*t+1)*L.length ≤ cost R L + D * (t*(t+1)) := by
  induction D generalizing L with
  | zero =>
    cases L with
    | nil => simp
    | cons x xs =>
      have : [x].length ≤ 0 := h [x] (by simp) (by simp)
      contradiction
  | succ D ih =>
    by_cases ne : L = []
    · simp [ne]
    obtain ⟨a, ha, low⟩ := minimum (degree R L) L ne
    let B := L.filter fun b => !(R a b)
    have capB : Cap R B D := by
      intro S hs pair
      have hh := h (a :: S) (by
        intro b hb
        rcases List.mem_cons.mp hb with rfl | hb
        · exact ha
        exact (List.mem_filter.mp (hs b hb)).1) (List.pairwise_cons.mpr ⟨by
          intro b hb
          simpa using (List.mem_filter.mp (hs b hb)).2, pair⟩)
      simpa using hh
    have mono : ∀ b, degree R B b ≤ degree R L b := by
      intro b
      unfold degree
      unfold B
      rw [List.filter_filter]
      apply List.Sublist.length_le
      have q := List.filter_sublist (p := fun c => !(R a c)) (l := L.filter (R b))
      rw [List.filter_filter] at q
      simpa only [Bool.and_comm] using q
    let d := degree R L a
    have sep : d + B.length = L.length := parts (R a) L
    have ch : d*d + cost R B ≤ cost R L :=
      charge (degree R L) (degree R B) (R a) d L low mono
    have rec := ih B capB
    have tan := tangent t d
    rw [← sep, Nat.mul_add, Nat.succ_mul D]
    omega

def square (x y : Nat) : Bool :=
  (List.range (x+y+1)).any fun r => decide (x = y + r*r ∨ y = x + r*r)

theorem square_spec (x y : Nat) : square x y = true ↔
    ∃ r : Nat, x = y + r*r ∨ y = x + r*r := by
  simp only [square, List.any_eq_true, List.mem_range, decide_eq_true_eq]
  constructor
  · rintro ⟨r, _, h⟩
    exact ⟨r, h⟩
  · rintro ⟨r, h⟩
    have le : r ≤ r*r := by
      cases r with
      | zero => exact Nat.zero_le _
      | succ n => rw [Nat.mul_succ]; omega
    exact ⟨r, by omega, h⟩

def Free (x y : Nat) : Prop :=
  ∀ r : Nat, r ≠ 0 → x ≠ y + r*r ∧ y ≠ x + r*r

def IndependentBound (M D : Nat) : Prop :=
  ∀ S : List Nat, (∀ a ∈ S, a < M) → S.Nodup → S.Pairwise Free → S.length ≤ D

theorem square_cap {M D : Nat} (h : IndependentBound M D) (L : List Nat)
    (inside : ∀ a ∈ L, a < M) : Cap square L D := by
  intro S hs pair
  apply h S (fun a ha => inside a (hs a ha))
  · apply List.Pairwise.imp _ pair
    intro x y he eq
    have yes := (square_spec x y).mpr ⟨0, Or.inl (by simpa using eq)⟩
    simp [he] at yes
  · apply List.Pairwise.imp _ pair
    intro x y he r _
    have no : ¬square x y = true := by simp [he]
    exact ⟨fun hxy => no ((square_spec _ _).mpr ⟨r, Or.inl hxy⟩),
      fun hyx => no ((square_spec _ _).mpr ⟨r, Or.inr hyx⟩)⟩

theorem aggregate {M D : Nat} (h : IndependentBound M D) (t : Nat)
    (rows : List (List Nat)) (inside : ∀ L ∈ rows, ∀ a ∈ L, a < M) :
    (2*t+1) * (rows.map List.length).sum ≤
      (rows.map (cost square)).sum + rows.length * (D * (t*(t+1))) := by
  induction rows with
  | nil => simp
  | cons L rows ih =>
    have step := supersaturation square t D L (square_cap h L (inside L (by simp)))
    have tail := ih (fun S hs => inside S (List.mem_cons.mpr (.inr hs)))
    simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.mul_add (2*t+1),
      Nat.succ_mul rows.length]
    omega

theorem transfer {M D : Nat} (h : IndependentBound M D) (t : Nat)
    (rows : List (List Nat)) (inside : ∀ L ∈ rows, ∀ a ∈ L, a < M)
    (m E T : Nat) (count : (rows.map List.length).sum = M*m)
    (upper : (rows.map (cost square)).sum ≤ M*m + 2*M*E)
    (num : rows.length ≤ T) :
    2*t*(M*m) ≤ 2*M*E + T * (D * (t*(t+1))) := by
  have bound := aggregate h t rows inside
  rw [count, Nat.add_mul, Nat.one_mul] at bound
  have := Nat.mul_le_mul_right (D * (t*(t+1))) num
  omega

#print axioms tangent
#print axioms minimum
#print axioms parts
#print axioms charge
#print axioms supersaturation
#print axioms square_spec
#print axioms square_cap
#print axioms aggregate
#print axioms transfer
end Steps17
