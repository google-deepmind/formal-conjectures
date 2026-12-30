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
# OEIS A351625

The sequence $a(n)$ is defined by $a(1) = 1$, $a(2) = 2$, and for $n > 2$, $a(n)$ is the smallest
positive integer not in $\{a(1), \dots, a(n-1)\}$ such that $\gcd(a(n), \max_{1 \le i < n} a(i)) > 1$.

It is conjectured that this sequence is a permutation of the positive integers (i.e., a bijection
from $\mathbb{N}^+$ to $\mathbb{N}^+$).

*References:*
- [OEIS A351625](https://oeis.org/A351625)
-/

@[expose] public section

namespace OeisA351625

/-- A sequence `a` (indexed from 1) follows the rule of OEIS A351625:
$a(1) = 1$, $a(2) = 2$, and for $n > 2$, $a(n)$ is the smallest positive integer
that has not appeared earlier and shares a factor with the largest earlier term. -/
def Follows (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ a 2 = 2 ∧
  ∀ n : ℕ, 3 ≤ n →
    0 < a n ∧
    (∀ m : ℕ, 1 ≤ m → m < n → a m ≠ a n) ∧
    1 < Nat.gcd (a n) ((Finset.Icc 1 (n - 1)).sup a) ∧
    ∀ k : ℕ, 0 < k → (∀ m : ℕ, 1 ≤ m → m < n → a m ≠ k) →
      1 < Nat.gcd k ((Finset.Icc 1 (n - 1)).sup a) → a n ≤ k

/-- OEIS A351625 is conjectured to be a permutation of the positive integers:
there is a sequence following the rule at every index, and it is a bijection
from the positive integers to the positive integers. -/
@[category research open, AMS 11]
theorem oeis_A351625_permutation :
    ∃ a : ℕ → ℕ, Follows a ∧ Set.BijOn a {n : ℕ | 0 < n} {m : ℕ | 0 < m} := by
  sorry

end OeisA351625
