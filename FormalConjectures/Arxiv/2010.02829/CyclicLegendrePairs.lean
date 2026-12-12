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

module

public import FormalConjecturesUtil
public import FormalConjectures.Arxiv.«2408.15611».PeriodicGolayPairs

/-!
# Cyclic Legendre pairs

Balonin and Đoković recall the conjecture that cyclic Legendre pairs exist at every odd
length greater than two. This is the unrestricted conjecture discussed before their
Conjecture 1, which further requires a pair of type 2.

*Reference:* N. A. Balonin and D. Ž. Đoković,
[Three new lengths for cyclic Legendre pairs](https://arxiv.org/abs/2010.02829), §4.
-/

@[expose] public section

namespace Arxiv.«2010.02829»

open Arxiv.«2408.15611» (BinarySequence periodicAutocorrelation)

/-- The two periodic autocorrelations sum to $-2$ at every nonzero cyclic shift. -/
def IsLegendrePair {v : ℕ} (a b : BinarySequence v) : Prop :=
  ∀ s : Fin v, s.val ≠ 0 → periodicAutocorrelation a s + periodicAutocorrelation b s = -2

/-- Swapping the sequences in a cyclic Legendre pair gives another cyclic Legendre pair. -/
@[category API, AMS 5 94]
theorem isLegendrePair_symm {v : ℕ} {a b : BinarySequence v} (h : IsLegendrePair a b) :
    IsLegendrePair b a := by
  intro s hs
  rw [add_comm]
  exact h s hs

/-- A length-three binary sequence with one negative entry. -/
def lengthThreeSeq : BinarySequence 3 :=
  ![⟨-1, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩]

/-- A length-five binary sequence with adjacent negative entries. -/
def lengthFiveA : BinarySequence 5 :=
  ![⟨-1, Or.inr rfl⟩, ⟨-1, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩]

/-- A length-five binary sequence with negative entries at indices zero and two. -/
def lengthFiveB : BinarySequence 5 :=
  ![⟨-1, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩, ⟨-1, Or.inr rfl⟩, ⟨1, Or.inl rfl⟩, ⟨1, Or.inl rfl⟩]

/-- At length three, a sequence with one negative entry can be paired with itself. -/
@[category test, AMS 5 94]
theorem length_three : IsLegendrePair lengthThreeSeq lengthThreeSeq := by
  intro s hs
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    norm_num [periodicAutocorrelation, lengthThreeSeq, Fin.sum_univ_three, Fin.add_def,
      Matrix.cons_val_two, Matrix.vecHead, Matrix.vecTail]

/-- At length five, adjacent and separated negative entries have complementary sidelobes. -/
@[category test, AMS 5 94]
theorem length_five : IsLegendrePair lengthFiveA lengthFiveB := by
  intro s hs
  fin_cases s
  · exact (hs rfl).elim
  all_goals
    norm_num [periodicAutocorrelation, lengthFiveA, lengthFiveB, Fin.sum_univ_five, Fin.add_def,
      Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
      Matrix.vecTail]

/-- Repeating the first length-five sequence fails the correlation condition at shift one. -/
@[category test, AMS 5 94]
theorem length_five_repeated : ¬ IsLegendrePair lengthFiveA lengthFiveA := by
  intro h
  have hsum := h (1 : Fin 5) (by decide)
  norm_num [periodicAutocorrelation, lengthFiveA, Fin.sum_univ_five, Fin.add_def,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.vecHead,
    Matrix.vecTail] at hsum

/-- Every odd length $v > 2$ admits a cyclic Legendre pair. -/
@[category research open, AMS 5 94]
theorem exists_legendrePair (v : ℕ) (hv : 2 < v) (hodd : Odd v) :
    ∃ a b : BinarySequence v, IsLegendrePair a b := by
  sorry

end Arxiv.«2010.02829»
