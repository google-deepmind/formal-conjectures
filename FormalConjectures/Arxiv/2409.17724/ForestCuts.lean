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
# Forest cuts in sparse graphs

A forest cut of a graph $G$ is a set $S$ of vertices such that $G - S$ is disconnected and the
subgraph induced by $S$ is a forest. Chen and Yu showed that every graph on $n$ vertices with
fewer than $2n - 3$ edges has an independent cut. The paper conjectures the analogue for forest
cuts: every graph on $n$ vertices with fewer than $3n - 6$ edges has a forest cut. The bound
would be sharp, since planar triangulations have $3n - 6$ edges and no forest cut. The conjecture
was independently proposed by Kaneko in 2003 and is known for planar graphs, for graphs with a
universal vertex, and for graphs with fewer than $11n/5 - 18/5$ edges.

*Reference:* [arxiv/2409.17724](https://arxiv.org/abs/2409.17724)
**Forest Cuts in Sparse Graphs**
by *Vsevolod Chernyshev, Johannes Rauch and Dieter Rautenbach*
-/

@[expose] public section

namespace Arxiv.«2409.17724»

open SimpleGraph

/-- A forest cut of `G` is a set of vertices `S` that induces a forest and whose removal
disconnects the graph. -/
def IsForestCut {V : Type*} (G : SimpleGraph V) (S : Set V) : Prop :=
  (G.induce S).IsAcyclic ∧ ¬ (G.induce Sᶜ).Preconnected

/-- Every graph on $n$ vertices with fewer than $3 \cdot n - 6$ edges has a forest cut. The
inequality is written as `edges + 6 < 3 * n` to avoid truncated subtraction. -/
@[category research open, AMS 5]
theorem forest_cut_of_edges_lt (n : ℕ) (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (h : G.edgeFinset.card + 6 < 3 * n) :
    ∃ S : Set (Fin n), IsForestCut G S := by
  sorry

end Arxiv.«2409.17724»
