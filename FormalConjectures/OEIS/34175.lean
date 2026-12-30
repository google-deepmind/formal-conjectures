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
# OEIS A034175

Let $a(n)$ be a sequence starting with $a(0) = 0$. For $n > 0$, $a(n)$ is the smallest non-negative
integer not already present in the sequence $\{a(0), \dots, a(n-1)\}$ such that $a(n) + a(n-1)$
is a perfect square. It is conjectured that this sequence is a permutation of the non-negative
integers.

*References:*
- [OEIS A034175](https://oeis.org/A034175)
-/

@[expose] public section

namespace OeisA034175

/-- A perfect square in the natural numbers. -/
def IsSquare (n : ℕ) : Prop := ∃ k : ℕ, k * k = n

/-- The property defining the sequence A034175. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 0 = 0 ∧ ∀ n, 0 < n →
    IsLeast {m : ℕ | (∀ i, i < n → a i ≠ m) ∧ IsSquare (a (n - 1) + m)} (a n)

/-- Conjecture that the sequence A034175 is a permutation of the natural numbers. -/
@[category research open, AMS 5 11]
theorem oeis_a034175_is_permutation :
    ∀ a : ℕ → ℕ, IsSeq a → Function.Bijective a := by
  sorry

end OeisA034175
