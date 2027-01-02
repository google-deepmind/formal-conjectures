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
# OEIS A380902

A380902 lists integers $k$ with at least one proper factorization (a multiset of integers each at least 2
with at least two factors) such that the sum of the squares of the factors equals $k$. It is conjectured
that this sequence is infinite.

*References:*
- [OEIS A380902](https://oeis.org/A380902)
-/

@[expose] public section

namespace OeisA380902

/-- A property that $k$ has a proper factorization whose squares sum to $k$. -/
def HasProperFactorizationSumSquares (k : ℕ) : Prop :=
  ∃ s : Multiset ℕ, 2 ≤ s.card ∧ (∀ x ∈ s, 2 ≤ x) ∧ s.prod = k ∧ (s.map (fun x => x ^ 2)).sum = k

/-- The set of such integers $k$ is infinite. -/
@[category research open, AMS 11]
theorem is_infinite : Set.Infinite {k : ℕ | HasProperFactorizationSumSquares k} := by
  sorry

@[category test, AMS 11]
theorem test_16 : HasProperFactorizationSumSquares 16 := by
  use {2, 2, 2, 2}
  decide

@[category test, AMS 11]
theorem test_27 : HasProperFactorizationSumSquares 27 := by
  use {3, 3, 3}
  decide

end OeisA380902
