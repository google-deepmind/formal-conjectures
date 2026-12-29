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
# Mathoverflow 50071

Let $A$ be a nonempty finite string of decimal digits that does not start with $0$, and let $B$ be
a nonempty finite string of decimal digits, possibly starting with $0$. Consider the numbers
$AB, AAB, AAAB, \ldots$ obtained by prepending repeated copies of $A$ to $B$.
Let $m(A, B)$ be the number of consecutive primes at the beginning of this list.
For example, $m(3, 1) = 7$, since $31, 331, \ldots, 33333331$ are prime.

Every value of $m$ is finite, as explained in the answers to the source question.
Is $m$ unbounded?

*References:*
- [mathoverflow/50071](https://mathoverflow.net/questions/50071), asked by user
  [*Dedalus*](https://mathoverflow.net/users/7607/dedalus).
-/

@[expose] public section

namespace Mathoverflow50071

/-- The natural number written by a list of decimal digits, most significant digit first. -/
def value (s : List ℕ) : ℕ := Nat.ofDigits 10 s.reverse

/-- The number written by $k$ copies of the digit string $A$ followed by the digit string $B$. -/
def term (A B : List ℕ) (k : ℕ) : ℕ :=
  value ((List.replicate k A).flatten ++ B)

/-- The first two terms for $A = 3$ and $B = 1$. -/
@[category test, AMS 11]
theorem term_three_one : term [3] [1] 1 = 31 ∧ term [3] [1] 2 = 331 := by
  decide

/-- Are there arbitrarily long initial runs of primes obtained by repeatedly prepending a fixed
digit string to a fixed suffix? -/
@[category research open, question, AMS 11]
theorem mathoverflow_50071 :
    ∀ N : ℕ, ∃ A B : List ℕ,
      A ≠ [] ∧ B ≠ [] ∧ (∀ d ∈ A, d < 10) ∧ (∀ d ∈ B, d < 10) ∧ A.head? ≠ some 0 ∧
      ∀ k : ℕ, 1 ≤ k → k ≤ N → (term A B k).Prime := by
  sorry

end Mathoverflow50071
