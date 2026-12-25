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
# Seymour's seagull problem

The *seagull problem*, attributed to Seymour (and possibly independently to Mader), asserts that
every $n$-vertex graph with no independent set of size $3$ contains the complete graph
$K_{\lceil n/2 \rceil}$ as a minor. It is an unproved consequence of Hadwiger's conjecture: a graph
with independence number at most $2$ has chromatic number at least $\lceil n/2 \rceil$.

The name comes from a *seagull*, an induced two-edge path, which appears in the proof of the best
known approximate bounds.

*References:*
* [OPG] *Seagull problem*, Open Problem Garden.
  [openproblemgarden.org](https://openproblemgarden.org/op/seagull_problem)
* [NS22] Norin, S. and Seymour, P. (2022). "Dense minors of graphs with independence number two."
  [arXiv:2206.00186](https://arxiv.org/abs/2206.00186)
-/

@[expose] public section

open SimpleGraph

namespace SeagullProblem

/--
`H` is a **minor** of `G` if there are pairwise disjoint, nonempty *branch sets* in `G`, one for
each vertex of `H`, each inducing a connected subgraph, such that any two branch sets
corresponding to adjacent vertices of `H` are joined by an edge of `G`.
-/
def IsMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ B : W → Set V,
    (∀ w, (B w).Nonempty) ∧
    (∀ w, (G.induce (B w)).Connected) ∧
    (∀ w w', w ≠ w' → Disjoint (B w) (B w')) ∧
    (∀ w w', H.Adj w w' → ∃ u ∈ B w, ∃ v ∈ B w', G.Adj u v)

/--
**Seymour's seagull problem.**

Every finite graph `G` on `n` vertices with independence number at most $2$ has
$K_{\lceil n/2 \rceil}$ as a minor.
-/
@[category research open, AMS 5]
theorem seagull_problem :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.indepNum ≤ 2 → IsMinor (⊤ : SimpleGraph (Fin ((Fintype.card V + 1) / 2))) G := by
  sorry

/-- A graph with at most one vertex has independence number at most $1$. -/
@[category test, AMS 5]
theorem indepNum_le_one_of_card_le_one {V : Type} [Fintype V] (G : SimpleGraph V)
    (h : Fintype.card V ≤ 1) : G.indepNum ≤ 1 := by
  classical
  have : G.indepNum ≤ Fintype.card V := by
    obtain ⟨s, hs⟩ := G.exists_isNIndepSet_indepNum
    rw [← hs.card_eq]
    exact Finset.card_le_univ s
  omega

/-- The complete graph on one vertex is a minor of every nonempty graph: take the branch set to
be a single vertex. -/
@[category test, AMS 5]
theorem complete_one_isMinor {V : Type} (G : SimpleGraph V) [Nonempty V] :
    IsMinor (⊤ : SimpleGraph (Fin 1)) G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  refine ⟨fun _ => {v}, fun _ => ⟨v, rfl⟩, fun _ => ?_, fun w w' h => absurd (Subsingleton.elim w w') h,
    fun w w' h => absurd (Subsingleton.elim w w') h.ne⟩
  exact SimpleGraph.Connected.of_subsingleton

/-- Every graph is a minor of itself, using singleton branch sets. -/
@[category test, AMS 5]
theorem isMinor_self {V : Type} (G : SimpleGraph V) : IsMinor G G := by
  refine ⟨fun v => {v}, fun _ => ⟨_, rfl⟩, fun _ => ?_, ?_, ?_⟩
  · exact SimpleGraph.Connected.of_subsingleton
  · intro w w' h
    exact Set.disjoint_singleton.mpr h
  · intro w w' h
    exact ⟨w, rfl, w', rfl, h⟩

end SeagullProblem
