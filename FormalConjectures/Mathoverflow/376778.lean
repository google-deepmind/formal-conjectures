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
# Mathoverflow 376778: Consecutive integers that are products of Fibonacci numbers

Let $\mathcal{M}$ be the set of positive integers that can be written as a product of Fibonacci
numbers $F_k$ with $k \ge 1$, allowing repetitions. There are infinitely many triples of
consecutive integers in $\mathcal{M}$. This file asks about runs of four or more consecutive
integers in $\mathcal{M}$.

*References:*
- [mathoverflow/376778](https://mathoverflow.net/questions/376778).
- [OEIS A065108](https://oeis.org/A065108).
- Asked by [*user38141*](https://mathoverflow.net/users/168895/user38141).
-/

@[expose] public section

namespace Mathoverflow376778

/-- $n$ is a positive integer that is a product of Fibonacci numbers $F_k$, $k \ge 1$. -/
def IsFibonacciProduct (n : ℕ) : Prop :=
  0 < n ∧ ∃ l : List ℕ, (∀ k ∈ l, 1 ≤ k) ∧ (l.map Nat.fib).prod = n

/-- Are there infinitely many runs of four consecutive positive integers, each of which is a
product of Fibonacci numbers? -/
@[category research open, question, AMS 11]
theorem mathoverflow_376778 :
    {n : ℕ | 0 < n ∧ ∀ j : ℕ, j < 4 → IsFibonacciProduct (n + j)}.Infinite := by
  sorry

end Mathoverflow376778
