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
# OEIS A359356

Let $a(n)$ be a sequence of distinct non-negative integers defined greedily such that
$a(n-1) + a(n)$ has only digits that are also present in the decimal expansion of $a(n)$.
Specifically, $a(n)$ is the smallest non-negative integer not used in $\{a(0), \dots, a(n-1)\}$
satisfying the condition for $n > 0$. It is conjectured that this sequence is a
permutation of the non-negative integers.

*References:*
- [OEIS A359356](https://oeis.org/A359356)
-/

@[expose] public section

namespace OeisA359356

/-- The condition that all decimal digits of $x + y$ are contained in the set of digits of $y$. -/
def DigitCondition (x y : Nat) : Prop :=
  ∀ d, d ∈ (x + y).digits 10 → d ∈ y.digits 10

/-- The property defining the sequence $a(n)$ as the lexicographically earliest sequence. -/
def IsSeq (a : Nat → Nat) : Prop :=
  ∀ n, IsLeast
    {m : ℕ | (∀ i < n, a i ≠ m) ∧ (n = 0 ∨ DigitCondition (a (n - 1)) m)} (a n)

/-- The conjecture states that the sequence defined by the greedy digit property
is a permutation of the non-negative integers. -/
@[category research open, AMS 5 11]
theorem oeis_a359356_bijective :
    ∀ a : Nat → Nat, IsSeq a → Function.Bijective a := by
  sorry

end OeisA359356
