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
# OEIS A354688

A sequence defined such that $a(1) = 1$ and for $n > 1$, $a(n)$ is the smallest positive number
not appearing previously, coprime to $a(n-1)$, and such that the difference $|a(n) - a(n-1)|$
has not appeared as a difference of previous terms. It is conjectured that this sequence is a
permutation of the positive integers.

*References:*
- [OEIS A354688](https://oeis.org/A354688)
-/

@[expose] public section

namespace OeisA354688
/-- The absolute difference between two natural numbers. -/
def diff (x y : ℕ) : ℕ := (x - y) + (y - x)

/-- The greedy characterization of OEIS A354688. -/
def IsSeq (a : ℕ → ℕ) : Prop :=
  a 1 = 1 ∧ ∀ n : ℕ, 1 < n →
    IsLeast {m : ℕ | 0 < m ∧ (∀ i : ℕ, 1 ≤ i → i < n → a i ≠ m) ∧
      Nat.Coprime m (a (n - 1)) ∧
      (∀ i : ℕ, 2 ≤ i → i < n → diff m (a (n - 1)) ≠ diff (a i) (a (i - 1)))} (a n)

/-- The conjecture that OEIS A354688 is a permutation of the positive integers. -/
@[category research open, AMS 5 11]
theorem is_permutation :
    ∀ a : ℕ → ℕ, IsSeq a → Set.BijOn a (Set.Ici 1) (Set.Ici 1) := by
  sorry

/-- The absolute difference between $2$ and $5$ is $3$. -/
@[category test, AMS 11]
theorem diff_two_five : diff 2 5 = 3 := by
  decide

end OeisA354688
