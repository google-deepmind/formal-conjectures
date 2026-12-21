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

namespace Zeros47

/-- Each row represents a distinct zero. Its multiplicity is extra + 1. -/
structure Row where
  line : Bool
  extra : Nat

abbrev Window := List Row

def tally (f : Row → Nat) : Window → Nat
  | [] => 0
  | z :: w => f z + tally f w

def total := tally (fun z => z.extra + 1)
def excess := tally (fun z => z.extra)
def repeated := tally (fun z => if z.extra = 0 then 0 else 1)
def allSimple := tally (fun z => if z.extra = 0 then 1 else 0)
def offSimple := tally (fun z => if z.line then 0 else if z.extra = 0 then 1 else 0)
def onSimple := tally (fun z => if z.line then if z.extra = 0 then 1 else 0 else 0)
def offMass := tally (fun z => if z.line then 0 else z.extra + 1)

theorem splitTotal (w : Window) : total w = w.length + excess w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    simp only [total, excess, tally, List.length_cons] at *
    omega

theorem splitRows (w : Window) : w.length = allSimple w + repeated w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    simp only [allSimple, repeated, tally, List.length_cons] at *
    split <;> omega

theorem splitSimple (w : Window) : allSimple w = onSimple w + offSimple w := by
  induction w with
  | nil => rfl
  | cons z w ih =>
    simp only [allSimple, onSimple, offSimple, tally] at *
    split <;> split <;> omega

theorem repeatedBound (w : Window) : repeated w ≤ excess w := by
  induction w with
  | nil => exact Nat.le_refl _
  | cons z w ih =>
    simp only [repeated, excess, tally] at *
    split <;> omega

theorem lineBounds (w : Window) :
    offSimple w ≤ offMass w ∧ offMass w + onSimple w ≤ total w := by
  induction w with
  | nil => exact ⟨Nat.le_refl _, Nat.le_refl _⟩
  | cons z w ih =>
    simp only [onSimple, offSimple, offMass, total, tally] at *
    split <;> split <;> omega

def distinctLoss (w : Window) := total w - w.length
def simpleLoss (w : Window) := total w - allSimple w
def lineLoss (w : Window) := total w - onSimple w

theorem losses (w : Window) :
    distinctLoss w = excess w ∧
    simpleLoss w = excess w + repeated w ∧
    lineLoss w = excess w + repeated w + offSimple w := by
  have := splitTotal w
  have := splitRows w
  have := splitSimple w
  unfold distinctLoss simpleLoss lineLoss
  omega

theorem sharpBounds (w : Window) :
    distinctLoss w ≤ simpleLoss w ∧ simpleLoss w ≤ 2 * distinctLoss w ∧
    simpleLoss w ≤ lineLoss w ∧ offMass w ≤ lineLoss w ∧
    lineLoss w ≤ offMass w + 2 * distinctLoss w := by
  have := losses w
  have := repeatedBound w
  have := lineBounds w
  unfold lineLoss at *
  omega

variable {α : Type} (high : Nat → α → Prop) (W : α → Window)

/-- Relative loss tending to zero, expressed with integer accuracy tests. -/
def Small (loss : Window → Nat) : Prop :=
  ∀ k : Nat, ∃ B : Nat, ∀ t, high B t → k * loss (W t) ≤ total (W t)

theorem smaller {f g : Window → Nat} (h : ∀ w, f w ≤ g w)
    (hg : Small high W g) : Small high W f := by
  intro k
  obtain ⟨b,hb⟩ := hg k
  exact ⟨b,fun t ht => Nat.le_trans (Nat.mul_le_mul_left k (h (W t))) (hb t ht)⟩

theorem distinctIff : Small high W distinctLoss ↔ Small high W simpleLoss := by
  constructor
  · intro h k
    obtain ⟨b,hb⟩ := h (k*2)
    refine ⟨b,fun t ht => ?_⟩
    have e := Nat.mul_le_mul_left k (sharpBounds (W t)).2.1
    rw [← Nat.mul_assoc] at e
    exact Nat.le_trans e (hb t ht)
  · exact smaller high W (fun w => (sharpBounds w).1)

theorem lineIff (nested : ∀ i j, i ≤ j → ∀ t, high j t → high i t) :
    Small high W lineLoss ↔ Small high W distinctLoss ∧ Small high W offMass := by
  constructor
  · intro h
    exact ⟨(distinctIff high W).mpr
      (smaller high W (fun w => (sharpBounds w).2.2.1) h),
      smaller high W (fun w => (sharpBounds w).2.2.2.1) h⟩
  · rintro ⟨hd,ho⟩ k
    obtain ⟨b,hb⟩ := hd (4*k)
    obtain ⟨c,hc⟩ := ho (2*k)
    refine ⟨max b c,fun t ht => ?_⟩
    have db := hb t (nested b _ (Nat.le_max_left b c) t ht)
    have oc := hc t (nested c _ (Nat.le_max_right b c) t ht)
    have e := Nat.mul_le_mul_left k (sharpBounds (W t)).2.2.2.2
    rw [Nat.left_distrib, Nat.mul_left_comm k 2] at e
    rw [Nat.mul_assoc] at db oc
    omega

#print axioms splitTotal
#print axioms splitRows
#print axioms splitSimple
#print axioms repeatedBound
#print axioms lineBounds
#print axioms losses
#print axioms sharpBounds
#print axioms smaller
#print axioms distinctIff
#print axioms lineIff

end Zeros47
