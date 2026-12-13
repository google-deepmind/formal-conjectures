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
# A371823: Triangle T(n, k) read by rows: maximum number of patterns of length k
# in a permutation from row n in A371822.

A371822 is the triangle whose n-th row is the lexicographically earliest permutation of
{1, ..., n} obtained from row n-1 by inserting the element n and optionally cyclically
shifting, so as to maximize the pattern density. Following the A371822 comments, the
overall pattern density of a permutation is the total number of distinct classical
patterns of all lengths that it contains. T(n, k) is then the number of distinct
patterns of length k in that row-n permutation.

The recorded conjecture is T(n, n-2) = ceiling(n*(n-1)/2) for n > 6. For integer n
the product n*(n-1) is even, so the ceiling equals n*(n-1)/2.

*References:*
- [A371823](https://oeis.org/A371823)
- [A371822](https://oeis.org/A371822)
-/

@[expose] public section

namespace OeisA371823

/-- Two finite sequences are order-isomorphic. -/
def SamePattern (xs π : List ℕ) : Prop :=
  ∃ h : xs.length = π.length,
    ∀ i j : ℕ, ∀ hi : i < xs.length, ∀ hj : j < xs.length,
      xs.get ⟨i, hi⟩ < xs.get ⟨j, hj⟩ ↔
        π.get ⟨i, h ▸ hi⟩ < π.get ⟨j, h ▸ hj⟩

/-- `π` is a permutation of `{1, ..., k}`, written in one-line notation. -/
def IsPermOf (k : ℕ) (π : List ℕ) : Prop :=
  π.length = k ∧ π.Nodup ∧ ∀ x ∈ π, 1 ≤ x ∧ x ≤ k

/-- Number of distinct classical patterns of length `k` in `σ`. -/
noncomputable def numPatterns (k : ℕ) (σ : List ℕ) : ℕ :=
  {π : List ℕ | IsPermOf k π ∧ ∃ xs, xs.Sublist σ ∧ SamePattern xs π}.ncard

/-- Overall pattern density: total number of distinct patterns of all lengths. -/
noncomputable def patternDensity (σ : List ℕ) : ℕ :=
  ∑ k ∈ Finset.range (σ.length + 1), numPatterns k σ

/-- Insert `x` so that it occupies index `i`. -/
def insertAt (i x : ℕ) (xs : List ℕ) : List ℕ :=
  xs.take i ++ x :: xs.drop i

/-- The lists obtained by inserting `n` into `prev` in every position and then
taking every cyclic shift. -/
def candidates (n : ℕ) (prev : List ℕ) : List (List ℕ) :=
  (List.range (prev.length + 1)).flatMap fun i =>
    let ins := insertAt i n prev
    (List.range (ins.length)).map fun r => ins.drop r ++ ins.take r

/-- The lexicographically earliest insertion-and-shift of `prev` with maximal
pattern density. -/
noncomputable def nextRow (n : ℕ) (prev : List ℕ) : List ℕ :=
  Classical.epsilon fun σ : List ℕ =>
    σ ∈ candidates n prev ∧
      ∀ τ ∈ candidates n prev,
        patternDensity τ < patternDensity σ ∨
          (patternDensity τ = patternDensity σ ∧ ¬ List.Lex (· < ·) τ σ)

/-- Row `n` of A371822 (row `0` is unused; row `1` is `[1]`). -/
noncomputable def row : ℕ → List ℕ
  | 0 => []
  | 1 => [1]
  | n + 2 => nextRow (n + 2) (row (n + 1))

/-- The triangle T(n, k): number of distinct length-`k` patterns in row `n`. -/
noncomputable def T (n k : ℕ) : ℕ :=
  numPatterns k (row n)

/-- The conjecture recorded in A371823: $T(n, n-2) = \lceil n(n-1)/2 \rceil$ for $n > 6$. -/
@[category research open, AMS 5]
theorem T_sub_two : ∀ n : ℕ, 6 < n → T n (n - 2) = n * (n - 1) / 2 := by
  sorry

end OeisA371823
