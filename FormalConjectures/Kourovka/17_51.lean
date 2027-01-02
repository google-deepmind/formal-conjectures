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
# Problem 17.51

by E. G. Zelenyuk, I. V. Protasov

*References:*
- [The Kourovka Notebook](https://arxiv.org/abs/1401.0300v52), Problem 17.51.
- I. Protasov and S. Slobodianiuk, *Factoring groups into dense subsets*,
  [arXiv:1602.01603](https://arxiv.org/abs/1602.01603).
-/

@[expose] public section

namespace Kourovka.«17.51»

/-- The space $X$ can be partitioned into a family of dense subsets indexed by $I$. -/
def HasDensePartition (X : Type*) [TopologicalSpace X] (I : Type*) : Prop :=
  ∃ A : I → Set X, (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
    (⋃ i, A i) = Set.univ ∧ ∀ i, Dense (A i)

/-- The topological group $G$ is non-discrete and contains no countable open subgroup of
exponent $2$. -/
def IsAdmissible (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ¬ DiscreteTopology G ∧
    ∀ H : Subgroup G, IsOpen (H : Set G) → (H : Set G).Countable → Monoid.exponent H ≠ 2

/--
Is it true that every non-discrete topological group containing no countable open subgroup of
exponent $2$ can be partitioned into two dense subsets?

Topological groups are assumed Hausdorff. If the group is abelian or countable, the answer is yes.

This was answered affirmatively by Nilradical's [solution and recorded
verification](https://nilradical.ai/results/kourovka-17-51/).
-/
@[category research solved, question, AMS 20 22 54]
theorem kourovka_17_51.parts.i :
    ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G), IsAdmissible G → HasDensePartition G (Fin 2) := by
  sorry

/--
Is it true that every non-discrete topological group containing no countable open subgroup of
exponent $2$ can be partitioned into infinitely many dense subsets?

Topological groups are assumed Hausdorff. If the group is abelian or countable, the answer is yes.

This was answered affirmatively by Nilradical's [solution and recorded
verification](https://nilradical.ai/results/kourovka-17-51/).
-/
@[category research solved, question, AMS 20 22 54]
theorem kourovka_17_51.parts.ii :
    ∀ (G : Type) (_ : Group G) (_ : TopologicalSpace G) (_ : IsTopologicalGroup G)
      (_ : T2Space G), IsAdmissible G → HasDensePartition G ℕ := by
  sorry

/-- A discrete space has no partition into two dense subsets. -/
@[category test, AMS 20 54]
theorem not_hasDensePartition_of_discrete (G : Type*) [Group G] [TopologicalSpace G]
    [DiscreteTopology G] : ¬ HasDensePartition G (Fin 2) := by
  rintro ⟨A, hdisj, -, hdense⟩
  have hall : ∀ i : Fin 2, (1 : G) ∈ A i := by
    intro i
    obtain ⟨x, hx, hxA⟩ :=
      (hdense i).exists_mem_open (isOpen_discrete ({1} : Set G)) ⟨1, rfl⟩
    have hx1 : x = 1 := hxA
    simpa [hx1] using hx
  exact Set.disjoint_left.mp (hdisj 0 1 (by decide)) (hall 0) (hall 1)

end Kourovka.«17.51»
