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
# OEIS A375563

The sequence $a(n)$ is defined by $a(1) = 1$. For $n > 1$, $a(n)$ is the smallest unused positive
integer that shares a factor with $a(n-1)$ if $a(n-1)$ is prime, otherwise $a(n)$ is coprime to
$a(n-1)$. It is conjectured that this sequence is a permutation of the positive integers.

*References:*
- [OEIS A375563](https://oeis.org/A375563)
-/

@[expose] public section

namespace OeisA375563

/-- A predicate checking if a sequence $a$ satisfies the recurrence for A375563. -/
def IsSeq (a : Nat → Nat) : Prop :=
  a 1 = 1 ∧ ∀ n, 1 < n →
    IsLeast {m : Nat | 0 < m ∧ (∀ i, 1 ≤ i ∧ i < n → a i ≠ m) ∧
    (if (a (n - 1)).Prime then Nat.gcd m (a (n - 1)) ≠ 1 else Nat.gcd m (a (n - 1)) = 1)} (a n)

/-- The conjecture that the sequence A375563 is a permutation of the positive integers. -/
@[category research open, AMS 5 11]
theorem oeis_a375563_is_bijection :
    ∀ a, IsSeq a → Set.BijOn a {n | 1 ≤ n} {n | 1 ≤ n} := by
  sorry

end OeisA375563
