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
# Integers missing from the sum-plus-product of a set

List the integers $n\ge 2$ that cannot be obtained by adding the sum and
the product of a finite set of distinct integers greater than $1$.

*References:*
- [A379680](https://oeis.org/A379680)
-/

@[expose] public section

namespace OeisA379680

/-- Membership in the sequence. Each element of a representing set is at most $n$. -/
def A (n : ℕ) : Prop :=
  2 ≤ n ∧ ∀ S ∈ (Finset.Icc 2 n).powerset, S.sum id + S.prod id ≠ n

@[category test, AMS 11]
theorem a_1 : A 2 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_2 : A 3 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_3 : A 5 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_4 : A 7 := by unfold A; decide +kernel

@[category test, AMS 11]
theorem a_5 : A 9 := by unfold A; decide +kernel

/--
"Is this sequence infinite?"
-/
@[category research open, question, AMS 11]
theorem infinite_exceptions : Set.Infinite {n | A n} := by
  sorry

end OeisA379680
