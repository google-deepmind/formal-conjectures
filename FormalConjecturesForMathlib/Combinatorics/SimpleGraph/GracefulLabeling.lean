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

public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Order.Interval.Finset.Nat

@[expose] public section

/-!
# Graceful and near-graceful graph labelings

This file defines the induced edge label `SimpleGraph.edgeLabel`, graceful labelings
`SimpleGraph.IsGracefulLabeling`, graceful graphs `SimpleGraph.IsGraceful`, and near-graceful
graphs `SimpleGraph.IsNearGraceful`.
-/

namespace SimpleGraph

/-- The label `|f(u) - f(v)|` induced on an edge by a vertex labeling `f`, as a function on
unordered pairs. -/
def edgeLabel {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => Int.natAbs ((f u : ℤ) - (f v : ℤ)), fun u v => by
    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
    rw [← Int.natAbs_neg, neg_sub]⟩

/-- `f` is a *graceful labeling* of a finite graph `G` with `m` edges if `f` is an injective
map into `{0, …, m}` whose induced edge labels `|f(u) - f(v)|` are exactly `{1, …, m}`. -/
def IsGracefulLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (f : V → ℕ) : Prop :=
  Function.Injective f ∧ (∀ v, f v ≤ G.edgeFinset.card) ∧
    G.edgeFinset.image (edgeLabel f) = Finset.Icc 1 G.edgeFinset.card

/-- `G` is *graceful* if it admits a graceful labeling. -/
def IsGraceful {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : V → ℕ, G.IsGracefulLabeling f

/-- `G` is *near-graceful* if its vertices can be injectively labelled by `0, …, m + 1`, where
`m` is the number of edges, so that the edge labels are exactly `1, …, m - 1, m + 1`. -/
def IsNearGraceful {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ G.edgeFinset.card + 1) ∧
    G.edgeFinset.image (edgeLabel f) =
      (Finset.Icc 1 G.edgeFinset.card).erase G.edgeFinset.card ∪ {G.edgeFinset.card + 1}

end SimpleGraph
