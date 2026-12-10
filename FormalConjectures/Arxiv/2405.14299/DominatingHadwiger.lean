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
# Dominating $K_t$-models

A dominating $K_t$-model in a graph $G$ is a sequence $(T_1, \dots, T_t)$ of pairwise disjoint
nonempty connected subgraphs of $G$ such that, for $1 \le i < j \le t$, every vertex of $T_j$ has a
neighbour in $T_i$. Dropping "every vertex" to "some vertex" gives the usual $K_t$-model, so a
graph has no $K_t$-model if and only if it is $K_t$-minor-free, and a graph with no dominating
$K_t$-model need not be $K_t$-minor-free. The paper asks whether the following strengthening of
Hadwiger's conjecture holds: every graph with no dominating $K_t$-model is $(t-1)$-colourable.
It is open already for $t = 5$.

*Reference:* [Dominating $K_t$-Models](https://arxiv.org/abs/2405.14299)

**Dominating $K_t$-Models**
by *Freddie Illingworth, David R. Wood*
-/

@[expose] public section

namespace Arxiv.«2405.14299»

variable {V : Type*}

/-- `T` is a dominating `K_t`-model in `G`: the `T i` are pairwise disjoint, nonempty and
connected in `G`, and for `i < j` every vertex of `T j` has a neighbour in `T i`. -/
def IsDominatingModel (G : SimpleGraph V) (t : ℕ) (T : Fin t → Set V) : Prop :=
  (∀ i, (T i).Nonempty) ∧ (∀ i, (G.induce (T i)).Connected) ∧
    (∀ i j, i ≠ j → Disjoint (T i) (T j)) ∧
    ∀ i j, i < j → ∀ v ∈ T j, ∃ u ∈ T i, G.Adj u v

/-- The graph `G` has a dominating `K_t`-model. -/
def HasDominatingModel (G : SimpleGraph V) (t : ℕ) : Prop :=
  ∃ T : Fin t → Set V, IsDominatingModel G t T

/-- A strengthening of Hadwiger's conjecture: every finite graph with no dominating
`K_t`-model is `(t - 1)`-colourable. -/
@[category research open, AMS 5]
theorem dominating_hadwiger (t : ℕ) [Finite V] (G : SimpleGraph V)
    (h : ¬ HasDominatingModel G t) : G.Colorable (t - 1) := by
  sorry

/-- The case `t = 5` of the question: is every graph with no dominating `K_5`-model
`4`-colourable? -/
@[category research open, AMS 5]
theorem dominating_hadwiger_five [Finite V] (G : SimpleGraph V)
    (h : ¬ HasDominatingModel G 5) : G.Colorable 4 := by
  sorry

end Arxiv.«2405.14299»
