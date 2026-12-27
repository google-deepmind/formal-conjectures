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
# Problem 16.89

by V. Tolstykh

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.89.
-/

@[expose] public section

namespace Kourovka.«16.89»

/--
(G. M. Bergman). Is it true that the automorphism group of every infinitely generated free group
has finite width?

The answer is affirmative for countably generated free groups. Every free group is isomorphic to
$\operatorname{FreeGroup}(X)$ for some set $X$, and it is infinitely generated exactly when $X$
is infinite.

The answer is affirmative. Nilradical's pinned theorem
[`Bergman.kourovka_16_89`](https://github.com/alunik/kourovka-lean/blob/7aadd605c7b65bc4c4adf8860caf630a09271a82/Kourovka/Problem1689/Bergman.lean#L70-L74)
applies to every infinite basis: it gives the same bound for each generating set and allows exactly
the same signed factors as finite width. Its [verification
record](https://github.com/alunik/kourovka-lean/blob/72f877756308a0d2fb1ab6e1ea42ac1728ef12be/Kourovka/Problem1689/verification.json)
reports a successful replay with the standard Lean axioms. [Nilradical
result](https://nilradical.ai/results/kourovka-16-89/).
-/
@[category research solved, question, AMS 20]
theorem kourovka_16_89 :
    ∀ (X : Type) [Infinite X], FiniteWidth.HasFiniteGroupWidth (MulAut (FreeGroup X)) := by
  sorry

/-- The whole group, taken as a generating set, expresses every element as a word of length one. -/
@[category test, AMS 20]
theorem exists_word_length_one {G : Type*} [Group G] (g : G) :
    ∃ l : List G, l.length ≤ 1 ∧ (∀ x ∈ l, x ∈ (Set.univ : Set G)) ∧ l.prod = g := by
  exact ⟨[g], by simp, by simp, by simp⟩

end Kourovka.«16.89»
