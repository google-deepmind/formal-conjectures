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
# OEIS A389713

The sequence $a(n)$ is defined by $a(1) = 3$, $a(2) = 5$, and for $n \ge 3$, $a(n)$ is the smallest prime
such that $a(n) - a(n-1) + 1$ is a previous term of the sequence.

The sequence begins $3, 5, 7, 11, 13, 17, 19, 23, 29, \dots$.
It is an open question whether this sequence can be continued indefinitely (i.e., whether a candidate prime
$p$ satisfying the condition exists at every step).

*References:*
- [OEIS A389713](https://oeis.org/A389713)
-/

@[expose] public section

namespace OeisA389713

/-- A sequence $a : \mathbb{N} \to \mathbb{N}$ satisfies the rule for OEIS A389713 if $a(1) = 3$ and,
for each $n \ge 2$, $a(n)$ is the smallest prime $p$ such that $p + 1 = a(n-1) + a(k)$ for some $1 \le k < n$. -/
def IsA389713 (a : ℕ → ℕ) : Prop :=
  a 1 = 3 ∧
  ∀ n : ℕ, 2 ≤ n →
    Nat.Prime (a n) ∧
    (∃ k, 1 ≤ k ∧ k < n ∧ a n + 1 = a (n - 1) + a k) ∧
    ∀ p : ℕ, Nat.Prime p → (∃ k, 1 ≤ k ∧ k < n ∧ p + 1 = a (n - 1) + a k) → a n ≤ p

/-- Is OEIS A389713 infinite (i.e., does a total sequence satisfying the definition exist)? -/
@[category research open, question, AMS 11]
theorem oeis_A389713_infinite : ∃ a : ℕ → ℕ, IsA389713 a := by
  sorry

end OeisA389713
