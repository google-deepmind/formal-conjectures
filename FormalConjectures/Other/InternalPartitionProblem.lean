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
# DeVos's internal partition problem for regular graphs

An *internal partition* (also called a *friendly partition*) of a graph is a partition of its
vertex set into two nonempty parts such that every vertex has at least as many neighbours in its
own part as in the other part.

DeVos asked whether, for every fixed positive integer $r$, all but finitely many $r$-regular
graphs admit an internal partition. This is known for $r \in \{3, 4, 5, 6, 8\}$.

*References:*
* [OPG] M. DeVos, *Friendly partitions*, Open Problem Garden.
  [openproblemgarden.org](https://openproblemgarden.org/op/friendly_partitions)
* [LZ26] Lin, S. and Zeng, Q. (2026). "Internal partitions of $5$-regular and $8$-regular graphs."
  [arXiv:2610.19014](https://arxiv.org/abs/2610.19014)
* [SYI+26] Shapko, D., Yurov, E., Iarochkin, D., Mamleev, A. and Solganik, A. (2026). "Regular graphs without internal partitions or external bisections."
  [arXiv:2612.27709](https://arxiv.org/abs/2612.27709)
-/

@[expose] public section

open SimpleGraph

namespace InternalPartitionProblem

/--
A set `A` of vertices is one side of an **internal partition** of `G` if `A` and its complement
are both nonempty and every vertex has at least as many neighbours in its own side as in the
other side.
-/
def IsInternalPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (A : Finset V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧
  ∀ v : V, (if v ∈ A then ((G.neighborFinset v) \ A).card ≤ ((G.neighborFinset v) ∩ A).card
    else ((G.neighborFinset v) ∩ A).card ≤ ((G.neighborFinset v) \ A).card)

/-- `G` has an internal partition. -/
def HasInternalPartition {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ A : Finset V, IsInternalPartition G A

/--
**DeVos's internal partition problem.**

For every positive integer $r$, all but finitely many $r$-regular graphs admit an internal
partition: there is a bound $N$ such that every $r$-regular graph on at least $N$ vertices has an
internal partition.
-/
@[category research open, question, AMS 5]
theorem internal_partition_problem :
    ∀ r : ℕ, 1 ≤ r → ∃ N : ℕ,
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree r → N ≤ Fintype.card V → HasInternalPartition G := by
  sorry

/--
**The internal partition problem holds for $5$-regular and $8$-regular graphs** (2026): every
$r$-regular graph on at least $10^7$ vertices, for $r \in \{5, 8\}$, has an internal partition.

*Reference:* [arXiv:2610.19014](https://arxiv.org/abs/2610.19014).
-/
@[category research solved, AMS 5]
theorem internal_partition_problem.variants.five_and_eight :
    ∀ r : ℕ, (r = 5 ∨ r = 8) →
      ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
        G.IsRegularOfDegree r → 10 ^ 7 ≤ Fintype.card V → HasInternalPartition G := by
  sorry

/-- The $4$-cycle $0 - 1 - 2 - 3 - 0$. -/
def cycleFour : SimpleGraph (Fin 4) where
  Adj i j := (i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val
  symm := ⟨fun _ _ h => h.symm⟩
  loopless := ⟨fun i h => by rcases h with h | h <;> omega⟩

instance : DecidableRel cycleFour.Adj := fun i j =>
  inferInstanceAs (Decidable ((i.val + 1) % 4 = j.val ∨ (j.val + 1) % 4 = i.val))

/-- The $4$-cycle has an internal partition into two adjacent pairs. -/
@[category test, AMS 5]
theorem cycleFour_hasInternalPartition : HasInternalPartition cycleFour := by
  refine ⟨{0, 1}, by decide, by decide, ?_⟩
  decide

/-- The cycle `0 - 1 - 2 - 3 - 0` is $2$-regular. -/
@[category test, AMS 5]
theorem cycleFour_isRegularOfDegree_two : cycleFour.IsRegularOfDegree 2 := by
  intro v
  revert v
  decide

/-- The edgeless graph on two vertices has an internal partition. -/
@[category test, AMS 5]
theorem bot_two_hasInternalPartition : HasInternalPartition (⊥ : SimpleGraph (Fin 2)) := by
  refine ⟨{0}, by decide, by decide, ?_⟩
  decide

/-- The empty set is not a side of an internal partition. -/
@[category test, AMS 5]
theorem not_isInternalPartition_empty {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : ¬ IsInternalPartition G ∅ := by
  rintro ⟨h, -⟩
  exact Finset.not_nonempty_empty h

end InternalPartitionProblem
