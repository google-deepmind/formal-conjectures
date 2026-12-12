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
# The list edge-coloring conjecture (list coloring conjecture)

For a finite loopless multigraph $G$, let $\chi'(G)$ denote its **chromatic index** (the minimum
number of colours in a proper edge-colouring, equivalently the chromatic number of its line graph
$L(G)$) and let $\chi'_L(G)$ denote its **list chromatic index** (the minimum $k$ such that every
assignment of lists of $k$ colours to the edges of $G$ admits a proper edge-colouring choosing
each edge's colour from its list, equivalently the list chromatic number of $L(G)$).

The **list edge-coloring conjecture** (often called simply the **list coloring conjecture**)
asserts that $\chi'_L(G) = \chi'(G)$ for every finite loopless multigraph $G$. Unlike Tutte's
nowhere-zero flow conjectures, the multigraph formulation is not known to reduce to simple graphs
and is central to the literature (for example, both Galvin's theorem for bipartite graphs [Ga95]
and Kahn's asymptotic theorem [Ka00] are formulated and proved for loopless multigraphs).

The conjecture was proposed independently in the 1970s and early 1980s by several authors
(including Vizing, Gupta, Albertson and Collins, Bollobás and Harris, and Erdős, Rubin and Taylor);
see Jensen and Toft [JT95, Problem 12.20] for the history.

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/List_edge-coloring)
* [JT95] Jensen, T. R. and Toft, B. (1995). *Graph Coloring Problems.* Wiley-Interscience,
  Problem 12.20.
* [Vi76] Vizing, V. G. (1976). "Coloring the vertices of a graph in prescribed colors."
  *Metody Diskret. Analiz.* 29, pp. 3--10.
* [Ga95] Galvin, F. (1995). "The list chromatic index of a bipartite multigraph."
  *J. Combin. Theory Ser. B* 63(1), pp. 153--158.
* [Ka96] Kahn, J. (1996). "Asymptotically good list-colorings."
  *J. Combin. Theory Ser. A* 73(1), pp. 1--59.
* [Ka00] Kahn, J. (2000). "Asymptotics of the list-chromatic index for multigraphs."
  *Random Structures Algorithms* 17(2), pp. 117--156.
-/

@[expose] public section

open SimpleGraph Graph

namespace ListEdgeColoringConjecture

/--
**The list edge-coloring conjecture (list coloring conjecture) for multigraphs.**

For every finite loopless multigraph $G$, its list chromatic index equals its chromatic index:
$$\chi'_L(G) = \chi'(G).$$

Equivalently, the line graph $L(G)$ of every finite loopless multigraph $G$ is chromatic-choosable.
-/
@[category research open, AMS 5]
theorem list_edge_coloring_conjecture :
    ∀ {α β : Type} (G : Graph α β) [G.Loopless],
      V(G).Finite → E(G).Finite →
      (G.lineGraph.listChromaticNumber : ℕ∞) = G.lineGraph.chromaticNumber := by
  sorry

/--
**Galvin's theorem (1995): bipartite multigraphs.**

Every finite loopless bipartite multigraph $G$ satisfies $\chi'_L(G) = \chi'(G)$ (and hence, by
Kőnig's line-colouring theorem, $\chi'_L(G) = \Delta(G)$).

*Reference:* [Ga95].
-/
@[category research solved, AMS 5]
theorem list_edge_coloring_conjecture.variants.bipartite
    {α β : Type} (G : Graph α β) [G.Loopless]
    (hV : V(G).Finite) (hE : E(G).Finite)
    (hbip : G.toSimpleGraph.IsBipartite) :
    (G.lineGraph.listChromaticNumber : ℕ∞) = G.lineGraph.chromaticNumber := by
  sorry

/--
**Dinitz's problem (1979), answered affirmatively by Galvin (1995).**

Is the complete bipartite graph $K_{n,n}$ $n$-edge-choosable — that is, given any $n \times n$
array of lists of $n$ colours, can one always choose one colour from each cell so that no colour
repeats in any row or column? Galvin [Ga95] proved that the answer is yes.

*Reference:* [Ga95].
-/
@[category research solved, question, AMS 5]
theorem list_edge_coloring_conjecture.variants.dinitz (n : ℕ) :
    (completeBipartiteGraph (Fin n) (Fin n)).lineGraph.IsKChoosable n := by
  sorry

/--
**Consequence of Kahn's asymptotic theorem (2000): multigraphs.**

As $\chi'(G) \to \infty$, the list chromatic index of any finite loopless multigraph $G$ satisfies
$\chi'_L(G) \le (1 + o(1))\,\chi'(G)$. Kahn [Ka00, Theorem 1.1] proved asymptotic agreement with
the fractional chromatic index, $\chi'_L(G) \sim \chi'_f(G)$ (extending the simple-graph result
[Ka96]); the stated upper bound follows from this asymptotic agreement together with
$\chi'_f(G) \le \chi'(G)$.

*References:* [Ka96], [Ka00].
-/
@[category research solved, AMS 5]
theorem list_edge_coloring_conjecture.variants.kahn_asymptotic :
    ∀ ε : ℝ, 0 < ε → ∃ C : ℕ,
      ∀ {α β : Type} (G : Graph α β) [G.Loopless],
        V(G).Finite → E(G).Finite →
        (C : ℕ∞) ≤ G.lineGraph.chromaticNumber →
        (G.lineGraph.listChromaticNumber : ℝ) ≤
          (1 + ε) * (G.lineGraph.chromaticNumber.toNat : ℝ) := by
  sorry

/--
**The trivial lower bound: $\chi'(G) \le \chi'_L(G)$.**

Every $k$-edge-choosable multigraph is $k$-edge-colourable, so the chromatic index never exceeds
the list chromatic index.
-/
@[category API, AMS 5]
theorem chromaticIndex_le_listChromaticIndex
    {α β : Type*} (G : Graph α β) (hE : E(G).Finite) :
    G.lineGraph.chromaticNumber ≤ G.lineGraph.listChromaticNumber := by
  have : Finite E(G) := hE.to_subtype
  exact G.lineGraph.chromaticNumber_le_listChromaticNumber

/--
The multigraph formulation for `Graph.ofSimpleGraph G` is equivalent to the simple-graph
formulation for `G`.
-/
@[category API, AMS 5]
theorem ofSimpleGraph_listChromaticNumber_eq_chromaticNumber_iff
    {V : Type*} (G : SimpleGraph V) :
    ((Graph.ofSimpleGraph G).lineGraph.listChromaticNumber : ℕ∞) =
      (Graph.ofSimpleGraph G).lineGraph.chromaticNumber ↔
    (G.lineGraph.listChromaticNumber : ℕ∞) = G.lineGraph.chromaticNumber := by
  have iso := Graph.lineGraphOfSimpleGraphIso G
  have hχ : (Graph.ofSimpleGraph G).lineGraph.chromaticNumber = G.lineGraph.chromaticNumber :=
    le_antisymm ((Graph.ofSimpleGraph G).lineGraph.chromaticNumber_mono_of_hom iso.toHom)
      (G.lineGraph.chromaticNumber_mono_of_hom iso.symm.toHom)
  rw [SimpleGraph.listChromaticNumber_congr iso, hχ]

/--
**Sanity check (multigraph with parallel edges): $k$-bond / banana multigraph.**

For two distinct vertices $u \ne v$ joined by $k$ parallel edges, every pair of edges is mutually
incident, so the line graph is $K_k$ and $\chi'_L(G) = \chi'(G) = k$.
-/
@[category test, AMS 5]
theorem list_edge_coloring_conjecture.variants.banana (k : ℕ) :
    let G : Graph Bool (Fin k) := Graph.banana false true Set.univ
    (G.lineGraph.listChromaticNumber : ℕ∞) = G.lineGraph.chromaticNumber ∧
      G.lineGraph.chromaticNumber = k := by
  intro G
  let e : Fin k ≃ E(G) :=
    (Equiv.Set.univ (Fin k)).symm.trans
      (Equiv.setCongr (Graph.edgeSet_banana false true Set.univ).symm)
  have : Fintype E(G) := Fintype.ofEquiv (Fin k) e
  have htop : G.lineGraph = ⊤ := Graph.lineGraph_banana_eq_top false true Set.univ
  have hcard : Fintype.card E(G) = k :=
    (Fintype.card_congr e.symm).trans (Fintype.card_fin k)
  rw [htop, SimpleGraph.listChromaticNumber_top, SimpleGraph.chromaticNumber_top, hcard]
  exact ⟨rfl, rfl⟩

/--
**Sanity check (simple graph): the triangle $K_3$.**

Every two distinct edges of $K_3$ share a vertex, so $L(K_3) = K_3$ and
$\chi'_L(K_3) = \chi'(K_3) = 3$.
-/
@[category test, AMS 5]
theorem list_edge_coloring_conjecture.variants.completeGraph_three :
    let K3 : SimpleGraph (Fin 3) := ⊤
    (K3.lineGraph.listChromaticNumber : ℕ∞) = K3.lineGraph.chromaticNumber ∧
      K3.lineGraph.chromaticNumber = 3 := by
  intro K3
  have htop : K3.lineGraph = ⊤ := by
    ext e f
    simp only [SimpleGraph.lineGraph_adj_iff_exists, SimpleGraph.top_adj, and_iff_left_iff_imp]
    intro _
    rcases e with ⟨e, he⟩
    rcases f with ⟨f, hf⟩
    induction e using Sym2.ind with | _ a b =>
    induction f using Sym2.ind with | _ c d =>
    have hab : a ≠ b := he
    have hcd : c ≠ d := hf
    fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases d <;> simp_all
  have hcard : Fintype.card K3.edgeSet = 3 := by
    decide
  rw [htop, SimpleGraph.listChromaticNumber_top, SimpleGraph.chromaticNumber_top, hcard]
  exact ⟨rfl, rfl⟩

end ListEdgeColoringConjecture
