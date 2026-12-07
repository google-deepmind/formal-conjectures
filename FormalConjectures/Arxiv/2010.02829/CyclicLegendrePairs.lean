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

/-- Binary sequence with negative signs at the positions in $S$. -/
private def signs {v : ℕ} (S : Finset (Fin v)) : BinarySequence v :=
  fun i => if i ∈ S then ⟨-1, Or.inr rfl⟩ else ⟨1, Or.inl rfl⟩

/-- At length three, a sequence with one negative entry can be paired with itself. -/
@[category test, AMS 5 94]
theorem length_three : IsLegendrePair (signs {0} : BinarySequence 3) (signs {0}) := by
  unfold IsLegendrePair
  decide

/-- At length five, adjacent and separated negative entries have complementary sidelobes. -/
@[category test, AMS 5 94]
theorem length_five : IsLegendrePair (signs {0, 1} : BinarySequence 5) (signs {0, 2}) := by
  unfold IsLegendrePair
  decide

/-- Repeating the first length-five sequence fails the correlation condition at shift one. -/
@[category test, AMS 5 94]
theorem length_five_repeated : ¬ IsLegendrePair (signs {0, 1} : BinarySequence 5)
    (signs {0, 1}) := by
  unfold IsLegendrePair
  decide

/-- Every odd length $v > 2$ admits a cyclic Legendre pair. -/
@[category research open, AMS 5 94]
theorem exists_legendrePair (v : ℕ) (hv : 2 < v) (hodd : Odd v) :
    ∃ a b : BinarySequence v, IsLegendrePair a b := by
  sorry

end Arxiv.«2010.02829»
