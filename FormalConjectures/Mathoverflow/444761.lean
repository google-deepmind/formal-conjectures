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
# Mathoverflow 444761: Sums of pairwise divisibility-incomparable strict partition numbers

Let $q(n)$ be the number of partitions of $n$ into distinct positive integers.
Zhi-Wei Sun conjectured that every positive integer is a sum of strict partition numbers
$q_1,\ldots,q_k$ such that $q_i$ does not divide $q_j$ whenever $i\ne j$.
Since every positive integer divides itself, the summands are necessarily distinct.

*References:*
- [mathoverflow/444761](https://mathoverflow.net/questions/444761).
- Asked by [*Zhi-Wei Sun*](https://mathoverflow.net/users/124654/zhi-wei-sun).
- [OEIS A000009](https://oeis.org/A000009).
-/

@[expose] public section

namespace Mathoverflow444761

/-- The number of partitions of $n$ into distinct positive integers. -/
def q (n : ℕ) : ℕ := (Nat.Partition.distincts n).card

/-- Every positive integer is a sum of strict partition numbers, none of which divides
another one. -/
@[category research open, AMS 5 11]
theorem mathoverflow_444761 :
    ∀ n : ℕ, 0 < n →
      ∃ S : Finset ℕ,
        (∀ s ∈ S, ∃ m : ℕ, 0 < m ∧ q m = s) ∧
        (∀ s ∈ S, ∀ t ∈ S, s ≠ t → ¬ s ∣ t) ∧
        ∑ s ∈ S, s = n := by
  sorry

end Mathoverflow444761
