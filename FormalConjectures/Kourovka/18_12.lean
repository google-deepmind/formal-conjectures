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
# Problem 18.12

by V. G. Bardakov

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.12.
-/


@[expose] public section

namespace Kourovka.«18.12»

open GromovPolynomialGrowth Filter
open scoped commutatorElement

/--
A finitely generated group has *exponential growth* if the growth function of some (equivalently,
every) finite generating set satisfies $\gamma(n) \geqslant c^n$ for some $c > 1$ and all large $n$.
-/
def HasExponentialGrowth (G : Type*) [Group G] : Prop :=
  ∃ S : Set G, S.Finite ∧ Subgroup.closure S = ⊤ ∧
    ∃ c : ℝ, 1 < c ∧ ∀ᶠ n : ℕ in atTop, c ^ n ≤ (GrowthFunction S n : ℝ)

/-- $g$ is a product of at most $m$ commutators. -/
def IsProductOfLECommutators {G : Type*} [Group G] (m : ℕ) (g : G) : Prop :=
  ∃ l : List G, l.length ≤ m ∧ (∀ x ∈ l, ∃ a b : G, x = ⁅a, b⁆) ∧ l.prod = g

/--
Let $G$ be a finitely generated group of intermediate growth. Is it true that there is a positive
integer $m$ such that every element of the derived subgroup $G'$ is a product of at most $m$
commutators?

This assertion is valid for groups of polynomial growth, since they are almost nilpotent by
Gromov's theorem. On the other hand, there are groups of exponential growth (for example, free
groups) for which this assertion is not true. Intermediate growth means that the growth is
neither polynomial nor exponential.
-/
@[category research open, question, AMS 20]
theorem kourovka_18_12 :
    ∀ (G : Type) (_ : Group G), Group.FG G →
      ¬ HasPolynomialGrowth G → ¬ HasExponentialGrowth G →
      ∃ m : ℕ, 0 < m ∧ ∀ g ∈ commutator G, IsProductOfLECommutators m g := by
  sorry

end Kourovka.«18.12»
