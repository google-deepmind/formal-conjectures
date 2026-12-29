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
# TxGraffiti Conjecture 3: independent domination versus saturation (regular)

*Reference:* [arxiv/2507.17780](https://arxiv.org/abs/2507.17780)
**In Reverie Together: Ten Years of Mathematical Discovery with a Machine
Collaborator** by *Randy Davila, Boris Brimkov, Ryan Pepper*

Conjecture 3 (open since 2020) asserts that for every $r$-regular graph $G$
(every vertex has degree $r$),
$$i(G) \le \mu^*(G),$$
where $i(G)$ is the independent domination number and $\mu^*(G)$ the saturation
number (minimum size of a maximal matching).

The conjecture is **false**. A 50-vertex cubic counterexample with
$\gamma(G) = 16 > 15 = \gamma_e(G) = \mu^*(G)$ (and hence $i(G) \ge 16 > 15$)
was established by Koyar Afrasyab in
[arXiv:2609.10783](https://arxiv.org/abs/2609.10783). Below we formalise an
independent 90-vertex connected cubic counterexample (`txg3Graph`) with
$i(G) = 28 > 27 \ge \mu^*(G)$, verified purely in Lean's kernel without
`native_decide`.
-/

@[expose] public section

open SimpleGraph
open SimpleGraph.CubicIndepDomination

namespace Arxiv.«2507.17780»

/--
TxGraffiti [Conjecture 3](https://arxiv.org/abs/2507.17780):
for every $r$-regular graph $G$ ($r \ge 1$),
$$i(G) \le \mu^*(G).$$

This conjecture is **false**. Prior refutation in the literature: Koyar Afrasyab,
*A 50-Vertex Cubic Counterexample to the Domination-versus-Edge-Domination
Conjecture*, [arXiv:2609.10783](https://arxiv.org/abs/2609.10783).

The proof below uses an independent 90-vertex connected 3-regular counterexample
`SimpleGraph.CubicIndepDomination.txg3Graph` (the incidence-plus-complement graph
of an unsatisfiable 27-variable, 36-clause $(3, B_2)$-SAT formula) satisfying
$i(G) = 28$ and $\mu^*(G) \le 27$.
-/
@[category research solved, AMS 5]
theorem tx_graffiti_conjecture_3 :
    ¬ ∀ (V : Type) [Fintype V] [DecidableEq V]
      (G : SimpleGraph V) [DecidableRel G.Adj]
      (r : ℕ) (_hReg : ∀ v, G.degree v = r) (_hr : 1 ≤ r),
      G.indepDominationNumber ≤ G.saturationNumber := by
  intro h
  have hle := h (Fin 90) txg3Graph 3 txg3Graph_degree (by omega)
  have hge := txg3Graph_indepDominationNumber_ge_28
  have hsat := txg3Graph_saturationNumber_le_27
  omega

end Arxiv.«2507.17780»
