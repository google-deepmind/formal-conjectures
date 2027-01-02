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
# OEIS A275972

A strict knapsack partition of $n$ is a finite set of positive integers summing to $n$ such that
any two distinct subsets have different sums. Let $a(n)$ be the number of such partitions.
It is conjectured that $a(n) < a(n + 1)$ if and only if $n$ is even and positive.

*References:*
- [OEIS A275972](https://oeis.org/A275972)
-/

@[expose] public section

namespace OeisA275972

open Classical in
/-- The number of sets of positive integers summing to $n$ whose subsets all have distinct sums. -/
noncomputable def a (n : ℕ) : ℕ :=
  ((Finset.Icc 1 n).powerset.filter fun s =>
    s.sum id = n ∧ ∀ u ∈ s.powerset, ∀ v ∈ s.powerset, u.sum id = v.sum id → u = v).card

/-- The number of strict knapsack partitions increases from $n$ to $n + 1$ exactly when
$n$ is even and positive. -/
@[category research open, AMS 5 11]
theorem strict_knapsack_growth :
    ∀ n : ℕ, a n < a (n + 1) ↔ Even n ∧ 0 < n := by
  sorry

/-- The empty partition is the only strict knapsack partition of $0$. -/
@[category test, AMS 5 11]
theorem a_zero : a 0 = 1 := by
  classical
  simp [a]
  decide

end OeisA275972
