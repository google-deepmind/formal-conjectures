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
# Vizing's planar graph conjecture

Vizing's theorem (1964) states that the chromatic index $\chi'(G)$ of any finite simple graph $G$
with maximum degree $\Delta(G)$ is either $\Delta(G)$ (Class 1) or $\Delta(G) + 1$ (Class 2).
In 1965, Vizing proved that every finite planar graph with maximum degree $\Delta(G) \ge 8$ is of
Class 1, constructed Class 2 planar graphs for every $\Delta \in \{2, 3, 4, 5\}$, and conjectured
that every finite planar graph with $\Delta(G) \ge 6$ is of Class 1.

Sanders and Zhao (2001) and independently Zhang (2000) proved the $\Delta = 7$ case, leaving
$\Delta = 6$ as the sole open case of Vizing's planar graph conjecture.

Planarity is formalized via `SimpleGraph.IsStraightLinePlanar` (existence of a planar
straight-line drawing, equivalent for finite graphs to topological planarity and
excluded-minor planarity by Fáry's and Wagner's theorems). The name
`SimpleGraph.IsPlanar` is left free for the Euler-genus definition of planarity, so that
this file and the Negami conjecture can share one such declaration.

*References:*
* [Vi65] V. G. Vizing, *Critical graphs with given chromatic class* (in Russian),
  Diskret. Analiz 5 (1965), 9–17.
* [SZ01] D. P. Sanders and Y. Zhao, *Planar graphs of maximum degree seven are class I*,
  J. Combin. Theory Ser. B 83 (2001), no. 2, 201–212.
  [doi:10.1006/jctb.2001.2047](https://doi.org/10.1006/jctb.2001.2047)
* [Zh00] L. Zhang, *Every planar graph with maximum degree 7 is of class 1*,
  Graphs Combin. 16 (2000), no. 4, 467–495.
  [doi:10.1007/s003730070009](https://doi.org/10.1007/s003730070009)
* [Wikipedia](https://en.wikipedia.org/wiki/Vizing%27s_theorem#Planar_graphs)
-/

@[expose] public section

open SimpleGraph

namespace VizingPlanarGraphConjecture

/--
**Vizing's planar graph conjecture (1965), the remaining open case $\Delta = 6$.**

Every finite simple planar graph with maximum degree $6$ is of Class 1, i.e., admits a proper
$6$-edge-coloring.
-/
@[category research open, AMS 5]
theorem vizing_planar_graph_conjecture
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : G.IsStraightLinePlanar) (hdeg : G.maxDegree = 6) :
    G.EdgeColorable 6 := by
  sorry

/--
**Vizing's planar graph conjecture (1965), general form ($\Delta \ge 6$).**

Every finite simple planar graph with maximum degree $\Delta(G) \ge 6$ is of Class 1, i.e.,
admits a proper $\Delta(G)$-edge-coloring. (The cases $\Delta \ge 8$ were proved by Vizing [Vi65]
and $\Delta = 7$ by Zhang [Zh00] and Sanders–Zhao [SZ01], so this is equivalent to the $\Delta = 6$
case.)
-/
@[category research open, AMS 5]
theorem vizing_planar_graph_conjecture.variants.ge_six
    {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (hplanar : G.IsStraightLinePlanar) (hdeg : 6 ≤ G.maxDegree) :
    G.EdgeColorable G.maxDegree := by
  sorry

/--
The triangle $K_3$ is a planar graph with maximum degree $2$ that is not $2$-edge-colorable
(a Class 2 planar graph), illustrating that the degree bound in Vizing's conjecture is necessary.
-/
@[category test, AMS 5]
theorem triangle_planar_class_two :
    (⊤ : SimpleGraph (Fin 3)).IsStraightLinePlanar ∧
    (⊤ : SimpleGraph (Fin 3)).maxDegree = 2 ∧
    ¬ (⊤ : SimpleGraph (Fin 3)).EdgeColorable 2 := by
  refine ⟨SimpleGraph.isStraightLinePlanar_top_fin3, by decide, ?_⟩
  rintro ⟨c, hc⟩
  let e01 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let e12 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  let e02 : (⊤ : SimpleGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
  have h1 : c e01 ≠ c e12 := hc e01 e12 (by decide) ⟨1, by simp [e01], by simp [e12]⟩
  have h2 : c e12 ≠ c e02 := hc e12 e02 (by decide) ⟨2, by simp [e12], by simp [e02]⟩
  have h3 : c e01 ≠ c e02 := hc e01 e02 (by decide) ⟨0, by simp [e01], by simp [e02]⟩
  have := c e01; have := c e12; have := c e02
  omega

end VizingPlanarGraphConjecture
