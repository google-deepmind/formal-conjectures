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
# Pattern counts in the rows of A371822

A371822 is a triangle of permutations. Row $n$ is the lexicographically earliest permutation of
$\{1, \dots, n\}$ that is obtained from row $n - 1$ by inserting $n$ and optionally shifting
cyclically, and that maximizes the pattern density. Following the comments in A371822, the
pattern density of a permutation is the total number of distinct classical patterns of all
lengths that it contains. A371823 gives $T(n, k)$, the number of distinct patterns of length $k$
in row $n$.

The published rows deviate from this rule at row $3$ only. The four permutations of length $3$
other than $[1, 2, 3]$ and $[3, 2, 1]$ all arise from $[1, 2]$ and all have the maximal pattern
density $4$. The lexicographically earliest of them is $[1, 3, 2]$, but A371822 lists $[3, 1, 2]$,
and all later rows are built from it. We therefore take row $3$ to be $[3, 1, 2]$ as published,
and use the rule from row $4$ on. We checked by computer that this reproduces every published row
of A371822 (rows $1$ to $14$) and every published term of A371823. The test theorems below
check rows $1$ to $6$ in Lean.

The conjecture recorded in A371823 is $T(n, n - 2) = \lceil n(n-1)/2 \rceil$ for $n > 6$.
Since $n(n-1)$ is even, the ceiling equals $n(n-1)/2$.

*References:*
- [A371823](https://oeis.org/A371823)
- [A371822](https://oeis.org/A371822)
-/

@[expose] public section

namespace OeisA371823

/-- The pattern of a list of distinct natural numbers: each entry is replaced by its rank, so
the result is a permutation of $\{1, \dots, k\}$ in one-line notation. -/
def pattern (xs : List ℕ) : List ℕ :=
  xs.map fun x => (xs.filter (· ≤ x)).length

/-- The number of distinct patterns of length `k` contained in `σ`. -/
def numPatterns (k : ℕ) (σ : List ℕ) : ℕ :=
  ((σ.sublistsLen k).map pattern).dedup.length

/-- The pattern density of `σ`: the total number of distinct patterns of all lengths. -/
def patternDensity (σ : List ℕ) : ℕ :=
  ∑ k ∈ Finset.range (σ.length + 1), numPatterns k σ

/-- The lists obtained from `prev` by inserting `n` at any position and then shifting cyclically
by any amount. -/
def candidates (n : ℕ) (prev : List ℕ) : List (List ℕ) :=
  (List.range (prev.length + 1)).flatMap fun i =>
    let ins := prev.take i ++ n :: prev.drop i
    (List.range ins.length).map fun r => ins.drop r ++ ins.take r

/-- `σ` is preferred to `τ`: it has a larger pattern density, or the same density and it is
lexicographically smaller. -/
def Better (σ τ : List ℕ) : Prop :=
  patternDensity τ < patternDensity σ ∨ (patternDensity σ = patternDensity τ ∧ σ < τ)

instance (σ τ : List ℕ) : Decidable (Better σ τ) := by
  unfold Better; infer_instance

/-- The lexicographically earliest candidate of maximal pattern density. -/
def nextRow (n : ℕ) (prev : List ℕ) : List ℕ :=
  (candidates n prev).foldl (fun best σ => if Better σ best then σ else best) (n :: prev)

/-- Row `n` of A371822. Rows `1` to `3` are as published; row `0` is unused. -/
def row : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | 2 => [1, 2]
  | 3 => [3, 1, 2]
  | n + 4 => nextRow (n + 4) (row (n + 3))

/-- The triangle $T(n, k)$: the number of distinct patterns of length `k` in row `n`. -/
def T (n k : ℕ) : ℕ :=
  numPatterns k (row n)

/-- Row $2$ is what the rule gives from row $1$. -/
@[category test, AMS 5]
theorem nextRow_two : nextRow 2 (row 1) = row 2 := by decide

/-- Rows $4$ to $6$ of A371822. -/
@[category test, AMS 5]
theorem row_four_to_six :
    row 4 = [3, 1, 4, 2] ∧ row 5 = [2, 5, 3, 1, 4] ∧ row 6 = [2, 5, 3, 6, 1, 4] := by
  decide +kernel

/-- Rows $1$ to $6$ of A371823. -/
@[category test, AMS 5]
theorem T_rows_one_to_six :
    (List.range 6).map (fun n => (List.range (n + 1)).map fun k => T (n + 1) (k + 1)) =
      [[1], [1, 1], [1, 2, 1], [1, 2, 4, 1], [1, 2, 6, 5, 1], [1, 2, 6, 12, 6, 1]] := by
  decide +kernel

/-- The conjecture recorded in A371823: $T(n, n - 2) = \lceil n(n-1)/2 \rceil$ for $n > 6$. -/
@[category research open, AMS 5]
theorem T_sub_two (n : ℕ) (hn : 6 < n) : T n (n - 2) = n * (n - 1) / 2 := by
  sorry

end OeisA371823
