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
# Comparing the numbers of subforests and subgraph-degree-tuples

For a finite graph `G`, the paper compares two numbers: the number of acyclic subgraphs of `G`
(spanning subgraphs without cycles), and the number of distinct tuples `(deg_H v)_v` realized as
vertex-degree tuples of subgraphs `H ≤ G`. For the `2 × n` grid graph the first number is OEIS
A022026 and the two numbers agree. The authors prove that they agree for complete bipartite
graphs, cactus graphs and generalized book graphs, and conjecture that they agree for every
bipartite graph, while for every non-bipartite graph the number of acyclic subgraphs is strictly
smaller.

*Reference:* [arxiv/2510.26936](https://arxiv.org/abs/2510.26936)
**Comparing the numbers of subforests and subgraph-degree-tuples**
by *Sergei Shteiner and Pavel Shteyner*
-/

@[expose] public section

namespace Arxiv.«2510.26936»

open SimpleGraph

/-- The set of acyclic subgraphs of `G` on the same vertex set. -/
def acyclicSubgraphs {V : Type*} (G : SimpleGraph V) : Set (SimpleGraph V) :=
  {H | H ≤ G ∧ H.IsAcyclic}

/-- The set of vertex-degree tuples realized by subgraphs of `G` on the same vertex set. -/
def subgraphDegreeTuples {V : Type*} (G : SimpleGraph V) : Set (V → ℕ) :=
  {d | ∃ H : SimpleGraph V, H ≤ G ∧ ∀ v, (H.neighborSet v).ncard = d v}

/-- For every finite bipartite graph, the number of acyclic subgraphs equals the number of
vertex-degree tuples realized by subgraphs. -/
@[category research open, AMS 5]
theorem ncard_acyclicSubgraphs_eq_of_isBipartite {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : G.IsBipartite) :
    (acyclicSubgraphs G).ncard = (subgraphDegreeTuples G).ncard := by
  sorry

/-- For every finite non-bipartite graph, the number of acyclic subgraphs is strictly smaller than
the number of vertex-degree tuples realized by subgraphs. -/
@[category research open, AMS 5]
theorem ncard_acyclicSubgraphs_lt_of_not_isBipartite {V : Type*} [Fintype V] (G : SimpleGraph V)
    (hG : ¬ G.IsBipartite) :
    (acyclicSubgraphs G).ncard < (subgraphDegreeTuples G).ncard := by
  sorry

end Arxiv.«2510.26936»
