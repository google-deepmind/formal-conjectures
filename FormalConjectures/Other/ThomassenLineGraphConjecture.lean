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
# Thomassen's conjecture on Hamiltonian line graphs

The line graph $L(G)$ of a graph $G$ has the edges of $G$ as vertices, two edges being adjacent
when they share an endpoint. Thomassen conjectured that every $4$-connected line graph is
Hamiltonian [Th86]. By Ryjáček's closure, it is equivalent to the Matthews–Sumner conjecture
that every $4$-connected claw-free graph is Hamiltonian [MS84], [Ry97].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/hamiltonian_cycles_in_line_graphs)
* [Th86] Thomassen, C. (1986). "Reflections on graph theory." *J. Graph Theory* 10,
  pp. 309--324.
* [MS84] Matthews, M. M., Sumner, D. P. (1984). "Hamiltonian results in $K_{1,3}$-free graphs."
  *J. Graph Theory* 8, pp. 139--146.
* [Ry97] Ryjáček, Z. (1997). "On a closure concept in claw-free graphs." *J. Combin. Theory
  Ser. B* 70, pp. 217--224.
* [Zh91] Zhan, S. (1991). "On hamiltonian line graphs and connectivity." *Discrete Math.* 89,
  pp. 89--95.
* [KV12] Kaiser, T., Vrána, P. (2012). "Hamilton cycles in 5-connected line graphs." *European
  J. Combin.* 33, pp. 924--947. [arXiv:1009.3754](https://arxiv.org/abs/1009.3754)
* [KRV26] Kabela, A., Ryjáček, Z., Vrána, P. "Equivalent formulation of Thomassen's conjecture
  using Tutte paths in claw-free graphs." *J. Graph Theory* (2026).
  [arXiv:1907.08029](https://arxiv.org/abs/1907.08029)
-/

@[expose] public section

open SimpleGraph

namespace ThomassenLineGraphConjecture

/--
**Thomassen's conjecture.** Every $4$-connected line graph is Hamiltonian [Th86]. Kabela,
Ryjáček and Vrána give an equivalent formulation in terms of Tutte paths [KRV26].

Here $G$ is a finite simple graph and `G.lineGraph` is its line graph $L(G)$, whose vertices are
the edges of $G$.
-/
@[category research open, AMS 5]
theorem thomassen_line_graph_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKConnected G.lineGraph 4 → G.lineGraph.IsHamiltonian := by
  sorry

/--
**The Matthews–Sumner conjecture.** Every $4$-connected claw-free graph is Hamiltonian [MS84].
A graph is claw-free when it has no induced $K_{1,3}$. This is equivalent to Thomassen's
conjecture [Ry97].
-/
@[category research open, AMS 5]
theorem thomassen_line_graph_conjecture.variants.matthews_sumner :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      ¬ (completeBipartiteGraph (Fin 1) (Fin 3)).IsIndContained G →
      IsKConnected G 4 → G.IsHamiltonian := by
  sorry

/-- Every $7$-connected line graph is Hamiltonian [Zh91]. -/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-21-000074"]
theorem thomassen_line_graph_conjecture.variants.seven_connected :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKConnected G.lineGraph 7 → G.lineGraph.IsHamiltonian := by
  sorry

open scoped Classical in
/-- Every $5$-connected line graph of minimum degree at least $6$ is Hamiltonian [KV12]. -/
@[category research solved, AMS 5]
theorem thomassen_line_graph_conjecture.variants.five_connected_minDegree_six :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      IsKConnected G.lineGraph 5 → 6 ≤ G.lineGraph.minDegree → G.lineGraph.IsHamiltonian := by
  sorry

end ThomassenLineGraphConjecture
