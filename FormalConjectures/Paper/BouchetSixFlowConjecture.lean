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
# Bouchet's 6-flow conjecture

A *signed graph* is a graph in which every edge is given a sign, $+$ or $-$. Following Bouchet,
each edge is regarded as made of two *half-edges*, one at each end. An *orientation* of a signed
graph assigns to every half-edge $h$ a direction $\tau(h) \in \{\pm 1\}$ such that the product of
the two half-edges of an edge $e$ equals $-\sigma(e)$: a positive edge is oriented like an
ordinary directed edge, while a negative edge has both arrowheads pointing towards its endpoints
or both pointing away from them. A signed graph together with an orientation is a *bidirected
graph*.

For an integer-valued function $\varphi$ on the edges, the boundary at a vertex $v$ is
$\partial \varphi(v) = \sum_{h \in H(v)} \tau(h) \varphi(e_h)$. The function $\varphi$ is a
*flow* if $\partial \varphi = 0$, and a *nowhere-zero $k$-flow* if moreover
$0 < |\varphi(e)| < k$ for every edge $e$. Whether a nowhere-zero $k$-flow exists does not depend
on the chosen orientation, nor on replacing the signature by an equivalent one.

Bouchet (1983) conjectured that every signed graph that admits a nowhere-zero integer flow
(a *flow-admissible* signed graph) admits a nowhere-zero $6$-flow. For graphs with all edges
positive this is Seymour's $6$-flow theorem. Bouchet proved the conjecture with $6$ replaced by
$216$ and gave a signed Petersen graph showing that $6$ would be best possible; the bound was
improved to $30$ by Zyka and independently by Fouquet, to $12$ by DeVos [De13], and to $11$ by
DeVos, Li, Lu, Luo, Zhang, and Zhang [DLLLZZ19]. The conjecture is known for $4$-edge-connected
signed graphs (Raspaud--Zhu) and for cyclically $5$-edge-connected cubic signed graphs
(Nurse, 2026), but remains open in general.

Here a signed graph is encoded by a finite edge type `E`, the two endpoints `endpt e false` and
`endpt e true` of each edge, and a sign `σ e`. This allows loops and multiple edges.

*References:*
* [Open Problem Garden: Bouchet's 6-flow conjecture](http://www.openproblemgarden.org/op/bouchets_6_flow_conjecture)
* [Bo83] A. Bouchet, *Nowhere-zero integral flows on a bidirected graph*, J. Combin. Theory
  Ser. B 34 (1983), 279--292.
* [De13] M. DeVos, *Flows on bidirected graphs*, [arXiv:1310.8406](https://arxiv.org/abs/1310.8406).
* [DLLLZZ19] M. DeVos, J. Li, Y. Lu, R. Luo, C.-Q. Zhang, and Z. Zhang, *Flows on flow-admissible
  signed graphs*, [arXiv:1908.10853](https://arxiv.org/abs/1908.10853).
* [Nu26] K. Nurse, *Bouchet's conjecture for cyclically 5-edge-connected, cubic signed graphs*,
  [arXiv:2601.05692](https://arxiv.org/abs/2601.05692).
-/

@[expose] public section

namespace BouchetSixFlowConjecture

open SignedGraph

/--
**Bouchet's 6-flow conjecture** (Bouchet, 1983).

Every finite signed graph that admits a nowhere-zero integer flow admits a nowhere-zero
$6$-flow.
-/
@[category research open, AMS 5]
theorem bouchet_six_flow_conjecture {V E : Type*} [DecidableEq V] [Fintype V] [Fintype E]
    (endpt : E → Bool → V) (σ : E → ℤ)
    (hσ : ∀ e, σ e = 1 ∨ σ e = -1) (h : HasNowhereZeroIntFlow endpt σ) :
    HasNowhereZeroKFlow endpt σ 6 := by
  sorry

end BouchetSixFlowConjecture
