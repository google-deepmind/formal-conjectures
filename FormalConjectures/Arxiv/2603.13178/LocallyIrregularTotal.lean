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
# Locally irregular total colorings

Colour both the vertices and the edges of a graph `G` with `k` colours. A colour class `i` gives a
total subgraph: its edges, its full vertices (the vertices of colour `i`) and its empty vertices
(the ends of its edges that have another colour). The *total degree* of a vertex in a class is the
number of edges of that colour at the vertex, plus $1$ if the vertex itself has that colour. The
colouring is locally irregular if in every class the two ends of every edge have different total
degrees. Let $\mathrm{tlir}(G)$ be the least number of colours that suffice. Baudon, Bensmail,
Przybyło and Woźniak conjectured in 2015 that $\mathrm{tlir}(G) \le 2$ for every graph. The paper
proves this for cacti, subcubic graphs and split graphs.

*Reference:* [arxiv/2603.13178](https://arxiv.org/abs/2603.13178)
**Locally Irregular Total Colorings of Graphs**
by *Anna Flaszczyńska, Aleksandra Gorzkowska, Igor Grzelec, Alfréd Onderko and Mariusz Woźniak*
-/

@[expose] public section

namespace Arxiv.«2603.13178»

variable {V : Type*} [Fintype V]

/-- The total degree of `v` in colour class `i`: the number of edges at `v` that have colour `i`,
plus $1$ if `v` has colour `i`. Here `cv` colours the vertices and `ce` colours the edges. The
values of `ce` on non-edges are ignored. -/
def totalDegree (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ} (cv : V → Fin k)
    (ce : Sym2 V → Fin k) (i : Fin k) (v : V) : ℕ :=
  (Finset.univ.filter fun w => G.Adj v w ∧ ce s(v, w) = i).card + if cv v = i then 1 else 0

/-- A total colouring with `k` colours is locally irregular if every edge has ends with different
total degrees in the colour class of the edge. -/
def IsLocallyIrregularTotalColoring (G : SimpleGraph V) [DecidableRel G.Adj] {k : ℕ}
    (cv : V → Fin k) (ce : Sym2 V → Fin k) : Prop :=
  ∀ u v, G.Adj u v →
    totalDegree G cv ce (ce s(u, v)) u ≠ totalDegree G cv ce (ce s(u, v)) v

/-- **Total Local Irregularity Conjecture**: every finite graph has a locally irregular total
colouring with $2$ colours. -/
@[category research open, AMS 5]
theorem tlir_le_two (G : SimpleGraph V) [DecidableRel G.Adj] :
    ∃ (cv : V → Fin 2) (ce : Sym2 V → Fin 2), IsLocallyIrregularTotalColoring G cv ce := by
  sorry

end Arxiv.«2603.13178»
