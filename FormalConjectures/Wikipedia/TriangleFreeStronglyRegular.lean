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
# Triangle-free strongly regular graphs

A strongly regular graph with parameters $(n, k, \lambda, \mu)$ is a $k$-regular graph on $n$
vertices in which any two adjacent vertices have exactly $\lambda$ common neighbours and any two
distinct non-adjacent vertices have exactly $\mu$ common neighbours. It is triangle-free when
$\lambda = 0$. Only seven connected triangle-free strongly regular graphs are known, apart from
the complete bipartite graphs $K_{k,k}$: the pentagon and the Petersen, Clebsch, Hoffman–Singleton,
Gewirtz, $M_{22}$ and Higman–Sims graphs.

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Strongly_regular_graph)
- [Wolfram MathWorld](https://mathworld.wolfram.com/StronglyRegularGraph.html)
- [Br] Brouwer, A. E., [*Parameters of strongly regular graphs*](https://aeb.win.tue.nl/graphs/srg/srgtab.html).
- [Go95] Godsil, C. D., *Problems in algebraic combinatorics*. Electron. J. Combin. 2 (1995), #F1.
  [doi:10.37236/1224](https://doi.org/10.37236/1224)
-/

@[expose] public section

open SimpleGraph

namespace TriangleFreeStronglyRegular

/-- The parameters $(n, k, \mu)$ of the seven known triangle-free strongly regular graphs with
$0 < \mu < k$: the pentagon and the Petersen, Clebsch, Hoffman–Singleton, Gewirtz, $M_{22}$ and
Higman–Sims graphs. -/
def knownParameters : Finset (ℕ × ℕ × ℕ) :=
  {(5, 2, 1), (10, 3, 1), (16, 5, 2), (50, 7, 1), (56, 10, 2), (77, 16, 4), (100, 22, 6)}

/--
Is there an eighth triangle-free strongly regular graph? [Go95, Problem 2.1]

The condition $0 < \mu < k$ excludes the trivial examples: $\mu = 0$ gives a graph in which
every component has at most two vertices, and $\mu = k$ gives the complete bipartite graph $K_{k,k}$.

A Moore graph of degree $57$ (`MooreGraph.moore_graph_degree_57`) would be such a graph, with
parameters $(3250, 57, 0, 1)$. The case $\mu = 2$ is also Kourovka Notebook, Problem 8.77.
-/
-- Formalisation note: each of the seven known graphs is determined by its parameters [Br], so an
-- eighth graph is the same as a graph with other parameters. `IsSRGWith` holds for the graph without
-- vertices with any `k` and `μ`, so `0 < n` is required.
@[category research open, question, AMS 5]
theorem eighth_triangle_free_srg :
    ∃ (n k μ : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj),
      0 < n ∧ 0 < μ ∧ μ < k ∧ G.IsSRGWith n k 0 μ ∧ (n, k, μ) ∉ knownParameters := by
  sorry

/--
Is there a strongly regular graph with parameters $(162, 21, 0, 3)$? This is the smallest open case
[Go95, p. 4], [Br].
-/
@[category research open, question, AMS 5]
theorem eighth_triangle_free_srg.variants.order_162 :
    ∃ (G : SimpleGraph (Fin 162)) (_ : DecidableRel G.Adj), G.IsSRGWith 162 21 0 3 := by
  sorry

/-- Is there a strongly regular graph with parameters $(210, 33, 0, 6)$? This case is open [Br]. -/
@[category research open, question, AMS 5]
theorem eighth_triangle_free_srg.variants.order_210 :
    ∃ (G : SimpleGraph (Fin 210)) (_ : DecidableRel G.Adj), G.IsSRGWith 210 33 0 6 := by
  sorry

/-- A graph with parameters $(162, 21, 0, 3)$ would be an eighth one. -/
@[category test, AMS 5]
theorem eighth_of_order_162 (h : type_of% eighth_triangle_free_srg.variants.order_162) :
    type_of% eighth_triangle_free_srg := by
  obtain ⟨G, hG, h⟩ := h
  exact ⟨162, 21, 3, G, hG, by norm_num, by norm_num, by norm_num, h, by decide⟩

/-- The parameters of a triangle-free strongly regular graph on a nonempty vertex set satisfy
$k (k - 1) = (n - k - 1) \mu$. -/
@[category test, AMS 5]
theorem param_eq {n k μ : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj] (hn : 0 < n)
    (h : G.IsSRGWith n k 0 μ) : k * (k - 1) = (n - k - 1) * μ := by
  simpa using IsSRGWith.param_eq G h hn

/-- The pentagon is strongly regular with parameters $(5, 2, 0, 1)$. -/
@[category test, AMS 5]
theorem pentagon_isSRGWith : (cycleGraph 5).IsSRGWith 5 2 0 1 where
  card := by simp
  regular := by unfold IsRegularOfDegree; decide +kernel
  of_adj := by decide +kernel
  of_not_adj := by unfold Pairwise; decide +kernel

/-- The Petersen graph is strongly regular with parameters $(10, 3, 0, 1)$. -/
@[category test, AMS 5]
theorem petersen_isSRGWith : petersenGraph.IsSRGWith 10 3 0 1 where
  card := by decide +kernel
  regular := by unfold IsRegularOfDegree; decide +kernel
  of_adj := by decide +kernel
  of_not_adj := by unfold Pairwise; decide +kernel

end TriangleFreeStronglyRegular
