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

/-- A group $G$ has *finite width* if for every generating set $X$ there is a bound $n$ such that
every element of $G$ is a product of at most $n$ elements of $X \cup X^{-1}$. The bound may depend
on $X$. This is the definition given in Problem 16.88. -/
def HasFiniteWidth (G : Type*) [Group G] : Prop :=
  ∀ X : Set G, Subgroup.closure X = ⊤ →
    ∃ n : ℕ, ∀ g : G, ∃ l : List G,
      l.length ≤ n ∧ (∀ x ∈ l, x ∈ X ∨ x⁻¹ ∈ X) ∧ l.prod = g

/--
(G. M. Bergman). Is it true that the automorphism group of every infinitely generated free group
has finite width?

The answer is affirmative for countably generated free groups. Every free group is isomorphic to
$\operatorname{FreeGroup}(X)$ for some set $X$, and it is infinitely generated exactly when $X$
is infinite.
-/
@[category research open, question, AMS 20]
theorem kourovka_16_89 :
    ∀ (X : Type) [Infinite X], HasFiniteWidth (MulAut (FreeGroup X)) := by
  sorry

/-- The whole group, taken as a generating set, expresses every element as a word of length one. -/
@[category test, AMS 20]
theorem exists_word_length_one {G : Type*} [Group G] (g : G) :
    ∃ l : List G, l.length ≤ 1 ∧ (∀ x ∈ l, x ∈ (Set.univ : Set G)) ∧ l.prod = g := by
  exact ⟨[g], by simp, by simp, by simp⟩

end Kourovka.«16.89»
