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
public import FormalConjectures.Arxiv.«1602.03722».BinaryGolayLengths

/-!
# The base sequence conjecture

Base sequences of lengths $m,n$ are four sign sequences of lengths $m,m,n,n$ whose
aperiodic autocorrelations sum to zero at each nonzero lag. The base sequence conjecture
asserts that such a quadruple exists for $m=n+1$ and every $n\ge 0$.

*References:*
* D. Ž. Đoković, [On the base sequence conjecture](https://arxiv.org/abs/1003.1454),
  Section 1, equation (1.1).
* X. Wang and J. Zhu, [On Base, Normal and Near-normal Sequences](https://arxiv.org/abs/2506.20296),
  Proposition 3.1.
-/

@[expose] public section

namespace Arxiv.«1003.1454»

open Arxiv.«1602.03722» (aperiodicAutocorrelation IsBinarySequence)

/-- A sign sequence of length $r$ has exactly $r$ entries, each equal to $1$ or $-1$. -/
def IsSignSequence (r : ℕ) (a : List ℤ) : Prop :=
  a.length = r ∧ IsBinarySequence a

/-- Membership in $BS(n+1,n)$. Lag $n$ still includes both endpoint products of the longer
sequences when $n>0$. -/
def IsBaseSequence (n : ℕ) (a b c d : List ℤ) : Prop :=
  IsSignSequence (n + 1) a ∧ IsSignSequence (n + 1) b ∧
    IsSignSequence n c ∧ IsSignSequence n d ∧
    ∀ k ∈ Finset.Icc 1 n, aperiodicAutocorrelation a k + aperiodicAutocorrelation b k +
      aperiodicAutocorrelation c k + aperiodicAutocorrelation d k = 0

instance (n : ℕ) (a b c d : List ℤ) : Decidable (IsBaseSequence n a b c d) := by
  unfold IsBaseSequence IsSignSequence IsBinarySequence
  infer_instance

/-- Once the lag reaches the length there are no overlapping entries. -/
@[category API, AMS 5 94]
theorem aperiodicAutocorrelation_eq_zero (a : List ℤ) {k : ℕ} (hk : a.length ≤ k) :
    aperiodicAutocorrelation a k = 0 := by
  simp [aperiodicAutocorrelation, List.drop_eq_nil_of_le hk]

/-- At $n=0$ only the longer sequences have entries. -/
@[category test, AMS 5 94]
theorem base_sequences_zero : IsBaseSequence 0 [1] [1] [] [] := by decide

/-- At $n=1$ the endpoint products cancel. -/
@[category test, AMS 5 94]
theorem base_sequences_one : IsBaseSequence 1 [1, 1] [1, -1] [1] [1] := by decide

/-- A quadruple that cancels at lags one and two. -/
@[category test, AMS 5 94]
theorem base_sequences_two :
    IsBaseSequence 2 [1, 1, 1] [1, 1, -1] [1, -1] [1, -1] := by decide

/-- Omitting the final lag would wrongly accept this all-positive quadruple. -/
@[category test, AMS 5 94]
theorem final_lag_fails : ¬ IsBaseSequence 1 [1, 1] [1, 1] [1] [1] := by decide

/-- At length one a zero entry is forbidden even though there is no positive overlap. -/
@[category test, AMS 5 94]
theorem zero_entry_fails : ¬ IsBaseSequence 0 [0] [1] [] [] := by decide

/-- The two shorter sequences must have exactly $n$ entries. -/
@[category test, AMS 5 94]
theorem wrong_length_fails : ¬ IsBaseSequence 1 [1, 1] [1, -1] [] [1] := by decide

/-- For every $n\ge 0$ there are base sequences of lengths $n+1,n$. -/
@[category research open, AMS 5 94]
theorem base_sequence_conjecture (n : ℕ) :
    ∃ a b c d : List ℤ, IsBaseSequence n a b c d := by
  sorry

end Arxiv.«1003.1454»
