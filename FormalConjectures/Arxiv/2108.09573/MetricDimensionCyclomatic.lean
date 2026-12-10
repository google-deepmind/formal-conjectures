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
# Metric dimensions vs. cyclomatic number of graphs with minimum degree at least two

*Reference:* [arXiv:2108.09573](https://arxiv.org/abs/2108.09573)
**Metric dimensions vs. cyclomatic number of graphs with minimum degree at least two**
by *Jelena Sedlar, Riste Škrekovski*
-/

@[expose] public section

namespace Arxiv.«2108.09573»

variable {V : Type*}

/-- A set `S` of vertices resolves the vertices of `G` if every vertex is determined by its
distances to the vertices of `S`. -/
def IsResolvingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ x y : V, (∀ s ∈ S, G.dist s x = G.dist s y) → x = y

/-- A set `S` of vertices resolves the edges of `G` if every edge is determined by its distances
to the vertices of `S`, where the distance from `s` to the edge `uw` is
$\min(d(s, u), d(s, w))$. -/
def IsEdgeResolvingSet (G : SimpleGraph V) (S : Set V) : Prop :=
  ∀ u w u' w' : V, G.Adj u w → G.Adj u' w' →
    (∀ s ∈ S, min (G.dist s u) (G.dist s w) = min (G.dist s u') (G.dist s w')) →
    s(u, w) = s(u', w')

/-- The vertex metric dimension: the size of a smallest vertex set resolving all vertices. -/
noncomputable def metricDimension (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsResolvingSet G S}

/-- The edge metric dimension: the size of a smallest vertex set resolving all edges. -/
noncomputable def edgeMetricDimension (G : SimpleGraph V) : ℕ :=
  sInf {k | ∃ S : Finset V, S.card = k ∧ IsEdgeResolvingSet G S}

/-- The cyclomatic number $c(G) = |E| - |V| + 1$ of a connected graph. -/
noncomputable def cyclomaticNumber [Fintype V] (G : SimpleGraph V) : ℕ :=
  G.edgeSet.ncard + 1 - Fintype.card V

/--
**Conjecture 2** (Sedlar, Škrekovski), vertex version. If `G` is a connected graph without
leaves that is not a cycle, then $\dim(G) \le 2c(G) - 1$. For a connected graph with minimum
degree at least two, being a cycle is equivalent to having as many edges as vertices.
The authors prove this for cacti and for graphs of minimum degree at least three.
-/
@[category research open, AMS 5]
theorem metric_dimension_le_two_mul_cyclomatic_sub_one [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hdeg : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (hcycle : Fintype.card V < G.edgeSet.ncard) :
    metricDimension G + 1 ≤ 2 * cyclomaticNumber G := by
  sorry

/--
**Conjecture 2** (Sedlar, Škrekovski), edge version. Under the same hypotheses,
$\operatorname{edim}(G) \le 2c(G) - 1$.
-/
@[category research open, AMS 5]
theorem edge_metric_dimension_le_two_mul_cyclomatic_sub_one [Fintype V] (G : SimpleGraph V)
    (hG : G.Connected) (hdeg : ∀ v, 2 ≤ (G.neighborSet v).ncard)
    (hcycle : Fintype.card V < G.edgeSet.ncard) :
    edgeMetricDimension G + 1 ≤ 2 * cyclomaticNumber G := by
  sorry

end Arxiv.«2108.09573»
