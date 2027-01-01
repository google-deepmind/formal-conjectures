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
# Partitioning an interval into zero-sum sets of reciprocals

*References:*
- [AEGH, MathOverflow 515850](https://mathoverflow.net/questions/515850)
-/

@[expose] public section

namespace Mathoverflow515850

/-- The largest possible number of nonempty parts. -/
def max_parts.answer : ℕ := sorry

/--
What is the largest number of parts in a partition of $\{3697,\ldots,4325\}$
into nonempty, pairwise disjoint sets $S$ with $\sum_{x\in S}x^{-1}=0$
modulo $10567^3$ for each part? All elements are units modulo $10567^3$.
-/
@[category research open, question value, AMS 5 11]
theorem max_parts :
    IsGreatest {n : ℕ | ∃ P : Finset (Finset ℕ), P.card = n ∧
      P.biUnion id = Finset.Icc 3697 4325 ∧
      (P : Set (Finset ℕ)).PairwiseDisjoint id ∧
      ∀ S ∈ P, S.Nonempty ∧ ∑ x ∈ S, (x : ZMod (10567 ^ 3))⁻¹ = 0}
      max_parts.answer := by
  sorry

end Mathoverflow515850
