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
# Mathoverflow 515132: Prime sums and products in the Ulam spiral

Consider the $(2n+1)\times(2n+1)$ Ulam spiral with $1$ at the center. Let $S(n)$ be the sum of
the prime entries on the central row and column, and let $P(n)$ be the product of the prime
entries on the two main diagonals. The values $n=18$ and $n=19$ satisfy $S(n)\mid P(n)$, and the
asker found no other solutions up to $n=10^6$.

*References:*
- [mathoverflow/515132](https://mathoverflow.net/questions/515132).
- Asked by [*Marco Ripà*](https://mathoverflow.net/users/481829/marco-rip%c3%a0).
-/

@[expose] public section

namespace Mathoverflow515132

/-- The four entries of the central row and column at distance $k\ge1$ from the center. -/
def axis (k : ℕ) : List ℕ :=
  [4 * k ^ 2 - 3 * k + 1, 4 * k ^ 2 - k + 1,
    4 * k ^ 2 + k + 1, 4 * k ^ 2 + 3 * k + 1]

/-- The four entries of the two main diagonals in the ring at distance $k\ge1$ from the center. -/
def diagonal (k : ℕ) : List ℕ :=
  [4 * k ^ 2 - 2 * k + 1, 4 * k ^ 2 + 1,
    4 * k ^ 2 + 2 * k + 1, 4 * k ^ 2 + 4 * k + 1]

/-- The sum of the prime entries on the central row and column. The center $1$ is not prime. -/
def S (n : ℕ) : ℕ :=
  ∑ k ∈ Finset.Icc 1 n, ((axis k).filter (fun p => decide p.Prime)).sum

/-- The product of the prime entries on the two main diagonals. -/
def P (n : ℕ) : ℕ :=
  ∏ k ∈ Finset.Icc 1 n, ((diagonal k).filter (fun p => decide p.Prime)).prod

/-- Are $18$ and $19$ the only positive integers $n$ for which $S(n)$ divides $P(n)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515132 :
    ∀ n : ℕ, 0 < n → (S n ∣ P n ↔ n = 18 ∨ n = 19) := by
  sorry

/-- Are there only finitely many positive integers $n$ for which $S(n)$ divides $P(n)$? -/
@[category research open, question, AMS 11]
theorem mathoverflow_515132.variants.finite :
    {n : ℕ | 0 < n ∧ S n ∣ P n}.Finite := by
  sorry

/-- The prime-axis sum for the first ring is $2$, and the prime-diagonal product is
$3\cdot5\cdot7=105$. -/
@[category test, AMS 11]
theorem first_ring : S 1 = 2 ∧ P 1 = 105 := by
  decide

end Mathoverflow515132
