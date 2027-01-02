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
# Problem 16.18

by V. V. Bludov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 16.18.
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), archived Problem 1.41, for the
  definition of a relatively convex subgroup.
-/

@[expose] public section

namespace Kourovka.«16.18»

/-- The relation $\le$ is a linear order on $G$. -/
def IsLinearOrderRelation {G : Type*} (le : G → G → Prop) : Prop :=
  (∀ a, le a a) ∧ (∀ a b c, le a b → le b c → le a c) ∧
    (∀ a b, le a b → le b a → a = b) ∧ (∀ a b, le a b ∨ le b a)

/-- The relation $\le$ is a linear order on $G$ invariant under left and right multiplication. -/
def IsLinearGroupOrder {G : Type*} [Group G] (le : G → G → Prop) : Prop :=
  IsLinearOrderRelation le ∧
    (∀ a b c : G, le a b → le (a * c) (b * c)) ∧
    (∀ a b c : G, le a b → le (c * a) (c * b))

/-- A group is *linearly orderable* if it admits a linear order invariant under both left and
right multiplication. -/
def IsLinearlyOrderable (G : Type*) [Group G] : Prop :=
  ∃ le : G → G → Prop, IsLinearGroupOrder le

/-- A subgroup is *relatively convex* if it is convex with respect to some linear ordering of
the whole group. Different subgroups may be convex with respect to different orderings. -/
def IsRelativelyConvex {G : Type*} [Group G] (H : Subgroup G) : Prop :=
  ∃ le : G → G → Prop, IsLinearGroupOrder le ∧
    ∀ a ∈ H, ∀ b ∈ H, ∀ x : G, le a x → le x b → x ∈ H

/-- The group $G$ is linearly orderable and soluble of derived length exactly $n$, and has
exactly one nontrivial proper normal relatively convex subgroup. The trivial subgroup is excluded
because it is always normal and convex in a bi-order. -/
def IsExample (G : Type*) [Group G] (n : ℕ) : Prop :=
  IsLinearlyOrderable G ∧
    Subgroup.derivedSeries G n = ⊥ ∧
    (∀ m < n, Subgroup.derivedSeries G m ≠ ⊥) ∧
    ∃! H : Subgroup G, H ≠ ⊤ ∧ H ≠ ⊥ ∧ H.Normal ∧ IsRelativelyConvex H

/--
(a) Does there exist a linearly orderable soluble group of derived length exactly $3$ that has
a single nontrivial proper normal relatively convex subgroup?

The answer is negative. Theorem 1 of Bludov and Martyanov gives a linearly orderable soluble group
of derived length three with at least two nontrivial proper normal relatively convex subgroups,
and their restatement of both parts excludes the trivial subgroup. [Bludov and Martyanov
(2025)](https://samm-bgu.ru/classes/pdfDL.ashx?id=27683). The statement is recorded here in
negated form.
-/
@[category research solved, question, AMS 6 20]
theorem kourovka_16_18.parts.i :
    ¬ (∃ (G : Type) (_ : Group G), IsExample G 3
) := by
  sorry

/--
(b) Does there exist, for every $n > 4$, a linearly orderable soluble group of derived length
exactly $n$ that has a single nontrivial proper normal relatively convex subgroup?

The answer is affirmative. Nilradical's December 2026 record gives, for every $n > 4$, a linearly
orderable soluble group of derived length exactly $n$ with a unique nontrivial proper normal
relatively convex subgroup, with a pinned Lean theorem and recorded verification. [Part (b) result
record](https://nilradical.ai/results/kourovka-16-18b/).
-/
@[category research solved, question, AMS 6 20]
theorem kourovka_16_18.parts.ii :
    ∀ n : ℕ, 4 < n → ∃ (G : Type) (_ : Group G), IsExample G n := by
  sorry

/-- In a linearly orderable group, the trivial subgroup is relatively convex. -/
@[category test, AMS 6 20]
theorem isRelativelyConvex_bot {G : Type*} [Group G] (hG : IsLinearlyOrderable G) :
    IsRelativelyConvex (⊥ : Subgroup G) := by
  obtain ⟨le, hle⟩ := hG
  refine ⟨le, hle, ?_⟩
  intro a ha b hb x hax hxb
  have ha' : a = 1 := Subgroup.mem_bot.mp ha
  have hb' : b = 1 := Subgroup.mem_bot.mp hb
  subst ha'
  subst hb'
  exact Subgroup.mem_bot.mpr (hle.1.2.2.1 x 1 (hxb) (hax))

end Kourovka.«16.18»
