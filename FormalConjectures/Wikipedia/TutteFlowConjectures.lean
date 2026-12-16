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
# Tutte's nowhere-zero flow conjectures

Although Tutte's flow conjectures are traditionally stated for finite multigraphs (allowing
parallel edges and loops), the formulations below on `SimpleGraph` are mathematically equivalent:
* For the **$5$-flow** and **$4$-flow** conjectures, deleting loops (which can independently carry
  flow $1$) and subdividing parallel edges turns any multigraph into a simple graph while
  preserving bridgelessness, the existence of a nowhere-zero $k$-flow, and the absence of a
  Petersen minor.
* For the **$3$-flow** conjecture, Kochol [Ko01] proved that the conjecture for all multigraphs
  is equivalent to its restriction to $5$-edge-connected simple graphs (hence also to
  $4$-edge-connected simple graphs).

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Nowhere-zero_flow#Flow_conjectures)
* [Open Problem Garden — 5-flow conjecture](https://www.openproblemgarden.org/op/5_flow_conjecture)
* [Open Problem Garden — 4-flow conjecture](https://www.openproblemgarden.org/op/4_flow_conjecture)
* [Open Problem Garden — 3-flow conjecture](https://www.openproblemgarden.org/op/3_flow_conjecture)
* [Tu54] Tutte, W. T. (1954). "A contribution to the theory of chromatic polynomials."
  *Canad. J. Math.* 6, pp. 80--91.
* [Tu66] Tutte, W. T. (1966). "On the algebraic theory of graph colorings."
  *J. Combin. Theory* 1, pp. 15--50.
* [Ja79] Jaeger, F. (1979). "Flows and generalized coloring theorems in graphs."
  *J. Combin. Theory Ser. B* 26, pp. 205--216.
* [Se81] Seymour, P. D. (1981). "Nowhere-zero 6-flows."
  *J. Combin. Theory Ser. B* 30, pp. 130--135.
* [Ko01] Kochol, M. (2001). "An equivalent version of the 3-flow conjecture."
  *J. Combin. Theory Ser. B* 83, pp. 258--261.
* [LTWZ13] Lovász, L. M., Thomassen, C., Wu, Y., and Zhang, C.-Q. (2013).
  "Nowhere-zero 3-flows and modulo $k$-orientations."
  *J. Combin. Theory Ser. B* 103, pp. 587--598.
-/

@[expose] public section

open SimpleGraph

namespace TutteFlowConjectures

/--
**Tutte's $5$-flow conjecture (1954).**

Every finite bridgeless graph admits a nowhere-zero $5$-flow.

*Reference:* [Tu54].
-/
@[category research open, AMS 5]
theorem tutte_five_flow_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.IsBridgeless → G.HasNowhereZeroFlow 5 := by
  sorry

/--
**Tutte's $4$-flow conjecture (1966).**

Every finite bridgeless graph with no Petersen graph minor admits a nowhere-zero $4$-flow.

*Reference:* [Tu66].
-/
@[category research open, AMS 5]
theorem tutte_four_flow_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.IsBridgeless → ¬ petersenGraph.IsMinor G → G.HasNowhereZeroFlow 4 := by
  sorry

/--
**Tutte's $3$-flow conjecture (1972).**

Every finite $4$-edge-connected graph admits a nowhere-zero $3$-flow.
-/
@[category research open, AMS 5]
theorem tutte_three_flow_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.IsEdgeConnected 4 → G.HasNowhereZeroFlow 3 := by
  sorry

/--
**Seymour's $6$-flow theorem (1981).**

Every finite bridgeless graph admits a nowhere-zero $6$-flow, improving Jaeger's $8$-flow
theorem [Ja79] and providing the best known general upper bound toward Tutte's $5$-flow conjecture.

*Reference:* [Se81].
-/
@[category research solved, AMS 5]
theorem tutte_five_flow_conjecture.variants.seymour_six_flow
    {V : Type} [Fintype V] (G : SimpleGraph V) (hbr : G.IsBridgeless) :
    G.HasNowhereZeroFlow 6 := by
  sorry

/--
**Lovász–Thomassen–Wu–Zhang theorem (2013).**

Every finite $6$-edge-connected graph admits a nowhere-zero $3$-flow, giving the strongest known
connectivity relaxation of Tutte's $3$-flow conjecture.

*Reference:* [LTWZ13].
-/
@[category research solved, AMS 5]
theorem tutte_three_flow_conjecture.variants.six_edge_connected
    {V : Type} [Fintype V] (G : SimpleGraph V) (hconn : G.IsEdgeConnected 6) :
    G.HasNowhereZeroFlow 3 := by
  sorry

/--
**Sanity test:** the triangle $K_3$ admits a nowhere-zero $2$-flow (directing its $3$-cycle with
flow $1$ along each edge), and hence also a nowhere-zero $5$-flow.
-/
@[category test, AMS 5]
theorem tutte_five_flow_conjecture.variants.completeGraph_three :
    (completeGraph (Fin 3)).HasNowhereZeroFlow 2 := by
  refine ⟨fun u v => if u = v then 0 else if (v.val + 3 - u.val) % 3 = 1 then 1 else -1,
    ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

end TutteFlowConjectures
