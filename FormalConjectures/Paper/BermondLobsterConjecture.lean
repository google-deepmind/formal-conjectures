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
# Bermond's lobster conjecture

A *lobster* is a tree that becomes a caterpillar when all its leaves are removed; equivalently,
a tree with a path such that every vertex of the tree is within distance $2$ of that path.

A *graceful labeling* of a tree $T$ with $m$ edges is an injective map $f$ from the vertices of
$T$ to ${0, dots, m}$ such that the absolute differences $|f(u) - f(v)|$ over the edges
${u, v}$ of $T$ are exactly ${1, dots, m}$.

Bermond conjectured in 1979 that every lobster is graceful. This is a special case of the
graceful tree conjecture; caterpillars are known to be graceful, but the lobster conjecture
remains open.

*References:*
* [MathWorld] E. W. Weisstein, *Bermond's Lobster Conjecture*.
  [mathworld.wolfram.com](https://mathworld.wolfram.com/BermondsLobsterConjecture.html)
* [Wikipedia] *Graceful labeling*.
  [en.wikipedia.org](https://en.wikipedia.org/wiki/Graceful_labeling)
-/

@[expose] public section

open SimpleGraph

namespace BermondLobsterConjecture

/--
A tree is a **lobster** if it has a path such that every vertex of the tree is within
distance $2$ of some vertex of the path.
-/
def IsLobster {V : Type*} (T : SimpleGraph V) : Prop :=
  T.IsTree ∧ ∃ (u v : V) (p : T.Walk u v), p.IsPath ∧
    ∀ x : V, ∃ y ∈ p.support, T.dist x y ≤ 2

/-- The edge label $|f(u) - f(v)|$ of an edge, as a function on unordered pairs. -/
def edgeLabel {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => ((f u : ℤ) - (f v : ℤ)).natAbs, fun u v => by
    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
    rw [← Int.natAbs_neg, neg_sub]⟩

/--
$f$ is a **graceful labeling** of $G$: it is injective, takes values in ${0, dots, m}$
where $m$ is the number of edges, and the edge labels are exactly ${1, dots, m}$.
-/
def IsGracefulLabeling {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ G.edgeFinset.card) ∧
    G.edgeFinset.image (edgeLabel f) = Finset.Icc 1 G.edgeFinset.card

/--
**Bermond's lobster conjecture (1979).**

Every lobster admits a graceful labeling.
-/
@[category research open, AMS 5]
theorem bermond_lobster_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (T : SimpleGraph V) [DecidableRel T.Adj],
      IsLobster T → ∃ f : V → ℕ, IsGracefulLabeling T f := by
  sorry

/-- The path on three vertices is a tree. -/
@[category test, AMS 5]
theorem isTree_pathGraph_three : (pathGraph 3).IsTree := isTree_pathGraph.mpr (by decide)

/-- The labeling $0, 2, 1$ is a graceful labeling of the path on three vertices. -/
@[category test, AMS 5]
theorem isGracefulLabeling_pathGraph_three :
    IsGracefulLabeling (pathGraph 3) ![0, 2, 1] := by
  refine ⟨?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- The path on three vertices is a lobster. -/
@[category test, AMS 5]
theorem isLobster_pathGraph_three : IsLobster (pathGraph 3) := by
  refine ⟨isTree_pathGraph_three, 0, 2,
    Walk.cons (show (pathGraph 3).Adj 0 1 by decide)
      (Walk.cons (show (pathGraph 3).Adj 1 2 by decide) Walk.nil), ?_, ?_⟩
  · simp [Walk.isPath_def]
  · intro x
    exact ⟨x, by fin_cases x <;> decide, by simp⟩

end BermondLobsterConjecture
