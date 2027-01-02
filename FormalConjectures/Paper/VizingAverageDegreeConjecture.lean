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
# Vizing's average degree conjecture (1968)

*References:*
* [Vi68] Vizing, V. G. (1968). "Some unsolved problems in graph theory."
  *Uspekhi Mat. Nauk* 23 (6), pp. 117--134;
  [*Russian Math. Surveys* 23 (6), pp. 125--141](https://www.mathnet.ru/links/158aca536db0fb1744c105d13f8fdd57/rm5685_eng.pdf).
* [Wo07] Woodall, D. R. (2007). "The average degree of an edge-chromatic critical graph II."
  *J. Graph Theory* 56 (3), pp. 194--218.
* [CZZ19] Cao, Y., Chen, G., Jing, G., Stiebitz, M., and Toft, B. (2019). "Graph edge coloring:
  a survey." *Graphs Combin.* 35, pp. 33--66.

By Vizing's theorem (1964), the chromatic index $\chi'(G)$ of any finite simple graph $G$ with
maximum degree $\Delta$ is either $\Delta$ (Class 1) or $\Delta + 1$ (Class 2). A connected
Class 2 graph $G$ is **edge-chromatic-critical** (or **$\Delta$-critical**) if deleting any
edge strictly lowers its chromatic index.

Vizing [Vi68] conjectured that every $\Delta$-critical graph $G$ on $n$ vertices has at least
$\frac{1}{2}(n(\Delta - 1) + 3)$ edges, i.e.,
$$2|E(G)| \ge (\Delta - 1)n + 3,$$
equivalently average degree $\bar{d}(G) \ge \Delta - 1 + \frac{3}{n}$. The conjecture is
sharp for $K_3$ and $K_5 - e$, and remains open in general.
-/

@[expose] public section

open SimpleGraph

namespace VizingAverageDegreeConjecture

/--
**Vizing's average degree conjecture (1968).**

Every edge-chromatic-critical finite simple graph $G$ on $n$ vertices with maximum degree
$\Delta$ satisfies
$$2|E(G)| \ge (\Delta - 1)n + 3.$$

*Reference:* [Vi68].
-/
@[category research open, AMS 5]
theorem vizing_average_degree_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsEdgeChromaticCritical →
      (G.maxDegree - 1) * Fintype.card V + 3 ≤ 2 * G.edgeFinset.card := by
  sorry

/-- Vizing's average degree bound is sharp for $K_3$: both sides equal $6$. -/
@[category test, AMS 5]
theorem vizing_average_degree_sharp_completeGraph_fin_three :
    ((⊤ : SimpleGraph (Fin 3)).maxDegree - 1) * Fintype.card (Fin 3) + 3 =
      2 * (⊤ : SimpleGraph (Fin 3)).edgeFinset.card := by
  decide

end VizingAverageDegreeConjecture
