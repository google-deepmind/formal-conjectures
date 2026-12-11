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
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Cycle
public import FormalConjecturesForMathlib.Combinatorics.SimpleGraph.Petersen

/-!
# The Petersen colouring conjecture (Jaeger 1988)

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Petersen_graph#Petersen_coloring_conjecture)
* [Ja88] Jaeger, F. (1988). "Nowhere-zero flow problems." In *Selected Topics in Graph
  Theory 3*, Academic Press, pp. 71--95.
* [Mk13] Mkrtchyan, V. V. (2013). "A remark on the Petersen coloring conjecture of Jaeger."
  *Australas. J. Combin.* 56, pp. 145--151.
* [HS14] Hägglund, J. and Steffen, E. (2014). "Petersen-colorings and some families of
  snarks." *Ars Math. Contemp.* 7, pp. 161--173.
* [Zh97] Zhang, C.-Q. (1997). *Integer flows and cycle covers of graphs.* Marcel Dekker.
* [GJMMMU26] Goedgebeur, J., Jooken, J., Máčajová, E., Mattiolo, D., Mazzuoccolo, G., and
  Ulyanov, N. (2026). "Disproving the Petersen Coloring Conjecture: Theoretical Analysis and an
  Infinite Family of Counterexamples." arXiv:2608.10028.
-/

@[expose] public section

open SimpleGraph Finset

namespace PetersenColoringConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A map `φ` on the edges of `G` into the edges of the Petersen graph `P` is a
**Petersen colouring** if for every vertex `v` of `G` there is a vertex `w` of `P` such that
`φ` maps the edges at `v` onto the edges at `w` (so in particular `φ` is a proper edge
colouring with the `15` edges of `P` as colours and every pair of adjacent edges goes to a pair
of adjacent edges). -/
def IsPetersenColoring (G : SimpleGraph V) [DecidableRel G.Adj]
    (φ : Sym2 V → Sym2 PetersenVertex) : Prop :=
  ∀ v : V, ∃ w : PetersenVertex,
    (G.incidenceFinset v).image φ = petersenGraph.incidenceFinset w ∧
      Set.InjOn φ (G.incidenceFinset v : Set (Sym2 V))

/--
**Disproof of the Petersen colouring conjecture (Jaeger 1988).**

Jaeger conjectured that every bridgeless cubic graph has a Petersen colouring: an edge colouring
by the edges of the Petersen graph such that the three edges at each vertex are mapped onto the
three edges at some vertex of the Petersen graph. Jaeger showed that this conjecture would imply
both the Berge–Fulkerson conjecture and the cycle double cover conjecture.

The conjecture is **false**, disproved in 2026 by Goedgebeur, Jooken, Máčajová, Mattiolo,
Mazzuoccolo, and Ulyanov [GJMMMU26] via an explicit `52`-vertex bridgeless cubic counterexample.
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-09-000061&version=1"]
theorem petersen_coloring_conjecture :
    ¬ (∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (∀ v, G.degree v = 3) → G.IsBridgeless →
      ∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ) := by
  sorry

/--
**Jaeger's reformulation: normal `5`-edge-colourings.**

A proper `5`-edge-colouring of a cubic graph is *normal* if every edge, together with its four
neighbouring edges, sees either exactly `3` or exactly `5` colours. Jaeger showed that a cubic
graph has a Petersen colouring iff it has a normal `5`-edge-colouring.

*Reference:* [Ja88].
-/
@[category research solved, AMS 5,
  formal_proof using lean4 at
    "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-04-000052"]
theorem petersen_coloring_conjecture.variants.normal_five_edge_coloring
    {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hcubic : ∀ v, G.degree v = 3) :
    (∃ φ : Sym2 V → Sym2 PetersenVertex, IsPetersenColoring G φ) ↔
    ∃ c : Sym2 V → Fin 5,
      (∀ e ∈ G.edgeFinset, ∀ f ∈ G.edgeFinset, e ≠ f → (∃ v, v ∈ e ∧ v ∈ f) → c e ≠ c f) ∧
      ∀ e ∈ G.edgeFinset,
        ((G.edgeFinset.filter fun f => ∃ v, v ∈ e ∧ v ∈ f).image c).card = 3 ∨
        ((G.edgeFinset.filter fun f => ∃ v, v ∈ e ∧ v ∈ f).image c).card = 5 := by
  sorry

/--
**The Petersen graph has a Petersen colouring: the identity.**

Taking `φ = id`, every vertex `v` of `P` witnesses its own incidence set.
-/
@[category test, AMS 5]
theorem petersen_coloring_conjecture.variants.petersenGraph :
    IsPetersenColoring petersenGraph id := fun v =>
  ⟨v, Finset.image_id, Set.injOn_id _⟩

end PetersenColoringConjecture
