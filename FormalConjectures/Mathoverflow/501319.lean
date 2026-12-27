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
# Mathoverflow 501319: Zeros of odd-index row sums of a triangular array

Let $T(n,k)$ for $1 \le k \le n$ be the triangular array with $T(1,1) = 1$, $T(n,1) = 0$ for
$n > 1$, and
$T(n,k) = 1 + \sum_{i=1}^{k-1} T(n-i,k-1) - \sum_{i=1}^{n-1} T(n-i,k)$
for $2 \le k \le n$, where entries outside the triangle are zero. Let $s(n)$ be the sum of
$T(n,k)$ over all odd $k$ with $1 \le k \le n$.

The source writes the sum as $\sum_{k=1}^{\lfloor n/2 \rfloor} T(n,2k-1)$. That range does not
reproduce the sequence listed in the source, which starts $1, 0, 3, -1, 3, 0, \ldots$. Summing
over all odd indices does reproduce it, and agrees with OEIS A389526.

*References:*
- [mathoverflow/501319](https://mathoverflow.net/questions/501319).
- Asked by Mats Granvik.
- [OEIS A389524](https://oeis.org/A389524) and [OEIS A389526](https://oeis.org/A389526).
-/

@[expose] public section

namespace Mathoverflow501319

/-- The next row of the array, given all preceding rows starting with the unused row $0$. -/
def nextRow (prev : List (ℕ → ℤ)) : ℕ → ℤ :=
  let n := prev.length
  let get (m k : ℕ) : ℤ := (prev.getD m (fun _ => 0)) k
  fun k =>
    if 1 ≤ k ∧ k ≤ n then
      if k = 1 then (if n = 1 then 1 else 0)
      else
        1 + ∑ i ∈ Finset.Icc 1 (k - 1), get (n - i) (k - 1)
          - ∑ i ∈ Finset.Icc 1 (n - 1), get (n - i) k
    else 0

/-- The rows $0, 1, \ldots, N$ of the array. -/
def rows : ℕ → List (ℕ → ℤ)
  | 0 => [fun _ => 0]
  | n + 1 =>
    let prev := rows n
    prev ++ [nextRow prev]

/-- The triangular array $T(n,k)$, equal to zero outside $1 \le k \le n$. -/
def T (n k : ℕ) : ℤ := ((rows n).getD n (fun _ => 0)) k

/-- The sum of $T(n,k)$ over the odd indices $1 \le k \le n$. -/
def s (n : ℕ) : ℤ := ∑ k ∈ (Finset.Icc 1 n).filter (fun k => Odd k), T n k

/-- If a positive integer $n$, other than $1$ and $4$, cannot be written as $ab + bc + ca$ with
positive integers $a, b, c$, must the odd-index row sum $s(n)$ be zero? The cases $n = 1$ and
$n = 4$ are excluded, since $s(1) = 1$ and $s(4) = -1$ while neither value is of the form
$ab + bc + ca$. -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_501319 :
    ∀ n : ℕ, 0 < n → n ≠ 1 → n ≠ 4 →
      (¬ ∃ a b c : ℕ, 0 < a ∧ 0 < b ∧ 0 < c ∧ n = a * b + b * c + c * a) →
      s n = 0 := by
  sorry

/-- Are there only finitely many positive integers $n$ for which $s(n) = 0$? -/
@[category research open, question, AMS 5 11]
theorem mathoverflow_501319.variants.finite_zeros :
    {n : ℕ | 0 < n ∧ s n = 0}.Finite := by
  sorry

@[category test, AMS 11]
theorem initial_terms : (List.range 10).map (fun k => s (k + 1)) =
    [1, 0, 3, -1, 3, 0, 5, -3, 4, 0] := by
  decide +kernel

end Mathoverflow501319
