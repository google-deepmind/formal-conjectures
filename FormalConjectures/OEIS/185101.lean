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

/-!
# $n$ written with the minimum number of terms in the base of noncomposites

A185101 writes $n$ in binary over the place values $1, 2, 3, 5, 7, 11, \dots$ (the noncomposites:
$1$ and the primes), using the minimum number of distinct place values that sum to $n$. The
entry relies on every positive integer being a sum of at most three distinct noncomposites.

*References:*
- [A185101](https://oeis.org/A185101)
- [A8578](https://oeis.org/A008578) (noncomposite numbers)
-/

@[expose] public section

namespace OeisA185101

/-- A noncomposite number: $1$ or a prime (A8578). -/
def IsNoncomposite (n : ℕ) : Prop := n = 1 ∨ n.Prime

/-- $n$ is the sum of at most three distinct noncomposites. -/
def A (n : ℕ) : Prop :=
  ∃ S : Finset ℕ, S.card ≤ 3 ∧ (∀ m ∈ S, IsNoncomposite m) ∧ ∑ m ∈ S, m = n

@[category test, AMS 11]
theorem a_1 : A 1 := ⟨{1}, by simp, by simp [IsNoncomposite], by simp⟩

@[category test, AMS 11]
theorem a_4 : A 4 := ⟨{1, 3}, by decide, by simp [IsNoncomposite]; norm_num, by decide⟩

@[category test, AMS 11]
theorem a_6 : A 6 := ⟨{1, 5}, by decide, by simp [IsNoncomposite]; norm_num, by decide⟩

@[category test, AMS 11]
theorem a_11 : A 11 := ⟨{11}, by decide, by simp [IsNoncomposite]; norm_num, by decide⟩

/-- The example of the entry: $57 = 29 + 11 + 17$. -/
@[category test, AMS 11]
theorem a_57 : A 57 := ⟨{11, 17, 29}, by decide, by simp [IsNoncomposite]; norm_num, by decide⟩

/--
"The above sequence uses the strong Goldbach conjecture that any integer is the sum of at most
three distinct summands."

Here the summands are distinct noncomposites, i.e. $1$ or primes, and integer is read as positive
integer.
-/
@[category research open, AMS 11]
theorem sum_of_at_most_three_distinct_noncomposites : ∀ n : ℕ, 1 ≤ n → A n := by
  sorry

end OeisA185101
