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
# Problem 18.3

by B. Amberg

*Reference:* [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 18.3.
-/

@[expose] public section

namespace Kourovka.«18.3»

/-- A group is *central-by-finite* if its centre has finite index. -/
def IsCentralByFinite (G : Type) [Group G] : Prop :=
  (Subgroup.center G).FiniteIndex

/-- A group is *metabelian* if its derived subgroup is abelian, that is, if the second term
$G''$ of its derived series is trivial. -/
def IsMetabelian (G : Type) [Group G] : Prop :=
  Subgroup.derivedSeries G 2 = ⊥

/-- A group is *metabelian-by-finite* if it has a metabelian subgroup of finite index. -/
def IsMetabelianByFinite (G : Type) [Group G] : Prop :=
  ∃ H : Subgroup G, H.FiniteIndex ∧ IsMetabelian H

/--
Let the group $G = AB$ be the product of two central-by-finite subgroups $A$ and $B$. By a
theorem of N. Chernikov, $G$ is soluble-by-finite. Is $G$ metabelian-by-finite?

Here $G = AB$ means that every element of $G$ is a product $ab$ with $a \in A$ and $b \in B$.

The answer is negative. Nilradical's [counterexample](https://nilradical.ai/results/kourovka-18-3/)
has the same factorization and center hypotheses and excludes every metabelian finite-index subgroup
of $G$. The statement is recorded here in negated form.
-/
@[category research solved, question, AMS 20]
theorem kourovka_18_3 :
    ¬ (∀ (G : Type) (_ : Group G) (A B : Subgroup G),
        (∀ g : G, ∃ a ∈ A, ∃ b ∈ B, g = a * b) →
        IsCentralByFinite A → IsCentralByFinite B → IsMetabelianByFinite G) := by
  sorry

end Kourovka.«18.3»
