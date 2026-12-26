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
# Mathoverflow 519933

A normal magic square of order $n$ is an $n \times n$ array containing each of the integers
$1, 2, \dots, n^2$ exactly once, in which every row, every column and both main diagonals have the
same sum. The conjecture asserts that for every normal magic square of order at least $3$, at
least one row, column or main diagonal satisfies one of four conditions:
1. it contains two consecutive integers;
2. it contains three distinct integers in arithmetic progression;
3. it contains three distinct integers $a, b, c$ with $a + b = c$;
4. it contains four distinct integers $a, b, c, d$ with $a + b = c + d$.

The author reports that there are no counterexamples for orders $3$ through $9$.

*References:*
- [mathoverflow/519933](https://mathoverflow.net/questions/519933), asked by user
  [*Tatsunori Irie*](https://mathoverflow.net/users/606714/tatsunori-irie).
-/

@[expose] public section

namespace Mathoverflow519933

/-- $M$ is a normal magic square: its entries are exactly $1, \dots, n^2$, and all rows,
columns and both main diagonals have the same sum. -/
def IsNormalMagicSquare {n : ℕ} (M : Matrix (Fin n) (Fin n) ℕ) : Prop :=
  Set.BijOn (fun p : Fin n × Fin n => M p.1 p.2) Set.univ (Set.Icc 1 (n ^ 2)) ∧
    ∃ t : ℕ, (∀ i, ∑ j, M i j = t) ∧ (∀ j, ∑ i, M i j = t) ∧
      ∑ i, M i i = t ∧ ∑ i, M i (Fin.rev i) = t

/-- The set $S$ satisfies at least one of the four additive conditions of the conjecture. -/
def SatisfiesCondition (S : Finset ℕ) : Prop :=
  (∃ a ∈ S, a + 1 ∈ S) ∨
  (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a < b ∧ b < c ∧ a + c = 2 * b) ∨
  (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ a + b = c) ∨
  (∃ a ∈ S, ∃ b ∈ S, ∃ c ∈ S, ∃ d ∈ S,
    [a, b, c, d].Nodup ∧ a + b = c + d)

/-- Every normal magic square of order at least $3$ has a row, a column or a main diagonal
satisfying at least one of the four conditions. -/
@[category research open, AMS 5 11]
theorem mathoverflow_519933 :
    ∀ n : ℕ, 3 ≤ n → ∀ M : Matrix (Fin n) (Fin n) ℕ, IsNormalMagicSquare M →
      (∃ i, SatisfiesCondition (Finset.univ.image (fun j => M i j))) ∨
      (∃ j, SatisfiesCondition (Finset.univ.image (fun i => M i j))) ∨
      SatisfiesCondition (Finset.univ.image (fun i => M i i)) ∨
      SatisfiesCondition (Finset.univ.image (fun i => M i (Fin.rev i))) := by
  sorry

end Mathoverflow519933
