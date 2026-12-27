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
# Mathoverflow 496220: Recursion for row polynomials of A381299

Let $T(n,k)$ be the number of ordered set partitions of $[n]$ with exactly $k$ descents
(OEIS A381299). A descent is a pair $(x,y)$ with $x>y$ such that the block of $x$ precedes the
block of $y$. The question conjectures that the row polynomials are given by an auxiliary
recursive family of polynomials.

*References:*
- [mathoverflow/496220](https://mathoverflow.net/questions/496220).
- [OEIS A381299](https://oeis.org/A381299).
-/

@[expose] public section

namespace Mathoverflow496220

open Polynomial

/-- The number of ordered set partitions of an $n$-element chain into $m$ blocks with exactly
$k$ descents. Each such partition corresponds uniquely to a surjective map sending every element
to the index of its block. -/
noncomputable def countBlocks (n m k : ℕ) : ℕ :=
  Nat.card {f : Fin n → Fin m // Function.Surjective f ∧
    (Finset.univ.filter (fun p : Fin n × Fin n => f p.1 < f p.2 ∧ p.2 < p.1)).card = k}

/-- OEIS A381299: the number $T(n,k)$ of ordered set partitions of $[n]$ with exactly
$k$ descents. Such a partition has at most $n$ blocks. -/
noncomputable def T (n k : ℕ) : ℕ :=
  ∑ m ∈ Finset.range (n + 1), countBlocks n m k

/-- The list $(R(n,0,x),\ldots,R(n,n,x))$, starting with $R(0,0,x)=1$ and satisfying
$R(n,0,x)=-1+2\sum_{j=0}^{n-1}R(n-1,j,x)$,
$R(n,k,x)=x^k\left(R(n,0,x)-\sum_{j=0}^{k-1}R(n-1,j,x)\right)$ for $0<k<n$, and
$R(n,n,x)=1$. -/
noncomputable def row : ℕ → List ℚ[X]
  | 0 => [1]
  | n + 1 =>
    let prev := row n
    let r0 : ℚ[X] := -1 + 2 * prev.sum
    (List.range (n + 2)).map fun k =>
      if k = 0 then r0
      else if k = n + 1 then 1
      else X ^ k * (r0 - ∑ j ∈ Finset.range k, prev.getD j 0)

/-- The auxiliary polynomial $R(n,k,x)$, for $0\le k\le n$. -/
noncomputable def R (n k : ℕ) : ℚ[X] :=
  (row n).getD k 0

/-- For every $n>0$,
$\frac{R(n+1,0,x)+1}{4}=\sum_{k=0}^{\binom n2}T(n,k)x^k$. -/
@[category research open, AMS 5 11]
theorem mathoverflow_496220 :
    ∀ n : ℕ, 0 < n →
      C (1 / 4 : ℚ) * (R (n + 1) 0 + 1) =
        ∑ k ∈ Finset.range (n.choose 2 + 1), C (T n k : ℚ) * X ^ k := by
  sorry

end Mathoverflow496220
