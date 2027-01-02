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
# Problem 18.83

by B. Poizat

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.83.
-/

@[expose] public section

namespace Kourovka.«18.83»

/-- A generating set $X$ of $G$ is slow if there is no uniform bound on the number of elements of
$X$ and their inverses needed to express every element of $G$ as a product. -/
def IsSlowGeneratingSet {G : Type*} [Group G] (X : Set G) : Prop :=
  Subgroup.closure X = ⊤ ∧
    ¬ ∃ n : ℕ, ∀ g : G, ∃ l : List G,
      l.length ≤ n ∧ (∀ x ∈ l, x ∈ X ∨ x⁻¹ ∈ X) ∧ l.prod = g

/--
Does there exist a countable infinite group that has no infinite slow generating set?
Uncountable groups with this property exist.

The answer is negative. The [Nilradical result
record](https://nilradical.ai/results/kourovka-18-83/) links to `Poizat.kourovka_18_83`, which gives
every countably infinite group an infinite generating set $S$ such that for each $n$ some element
lies outside $(\{1\} \cup S \cup S^{-1})^n$. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_83 :
    ¬ (∃ (G : Type) (_ : Group G), Countable G ∧ Infinite G ∧
        ¬ ∃ X : Set G, X.Infinite ∧ IsSlowGeneratingSet X) := by
  sorry

end Kourovka.«18.83»
