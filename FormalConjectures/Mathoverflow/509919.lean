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
# Mathoverflow 509919

For a positive integer $n$, let $d_1<d_2<\dots<d_{\tau(n)}$ be its positive divisors.
For a fixed positive integer $k$, are there only finitely many positive integers $n$ with
$k\le\tau(n)$ such that $n=d_1^2+\dots+d_k^2$?

The answer is known to be positive for $k\in\{1,2,3,4,5,6\}$. For $k=11$, an example is
$n=1860$.

*References:*
- [mathoverflow/509919](https://mathoverflow.net/questions/509919), asked by user
  [*Lingling Tong*](https://mathoverflow.net/users/520102/lingling-tong).
- [A185584](https://oeis.org/A185584)
- [A185873](https://oeis.org/A185873)
-/

@[expose] public section

namespace Mathoverflow509919

/-- The sum of the squares of the $k$ smallest positive divisors of $n$
(or of all of them if $n$ has fewer than $k$ divisors). -/
def sumSquaresSmallestDivisors (k n : ℕ) : ℕ :=
  ((((List.range (n + 1)).filter (fun d => d ∣ n)).take k).map (· ^ 2)).sum

/-- For every fixed positive integer $k$, are there only finitely many positive integers $n$
with at least $k$ divisors that equal the sum of the squares of their $k$ smallest divisors? -/
@[category research open, question, AMS 11]
theorem mathoverflow_509919 :
    ∀ k : ℕ, 0 < k →
      {n : ℕ | 0 < n ∧ k ≤ n.divisors.card ∧ n = sumSquaresSmallestDivisors k n}.Finite := by
  sorry

/-- The number $130$ is the sum of the squares of its four smallest divisors. -/
@[category test, AMS 11]
theorem mathoverflow_509919.test_130 : 130 = sumSquaresSmallestDivisors 4 130 := by
  decide +kernel

end Mathoverflow509919
