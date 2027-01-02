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
# Grünbaum–Nash-Williams conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Gr%C3%BCnbaum%E2%80%93Nash-Williams_conjecture)
* [Gr70] Grünbaum, B. (1970). "Polytopes, graphs, and complexes." *Bull. Amer. Math. Soc.* 76,
  pp. 1131--1201.
* [NW73] Nash-Williams, C. St. J. A. (1973). "Unexplored and semi-explored territories in graph
  theory." In *New Directions in the Theory of Graphs*, Academic Press, pp. 149--186.
* [Gu26] Gu, Q. (2026). "Four-connected toroidal graphs are Hamiltonian: a proof of the
  Grünbaum–Nash-Williams conjecture." [Hexagon 2612.01537](https://hexagonmath.org/2612.01537).
-/

@[expose] public section

open SimpleGraph

namespace GrunbaumNashWilliamsConjecture

variable {V : Type*}

/-- A crossing-free drawing of the graph `G` in the topological space `X`. The vertices are placed
at distinct points. Each dart is drawn as an injective path between the positions of its ends, and
the reversed dart is drawn as the reversed path. The interior of each path meets no vertex, and the
interiors of the paths of distinct edges are disjoint. -/
structure Drawing (G : SimpleGraph V) (X : Type*) [TopologicalSpace X] where
  /-- The position of each vertex. -/
  pos : V → X
  /-- Distinct vertices are placed at distinct points. -/
  pos_injective : Function.Injective pos
  /-- The path that draws each dart. -/
  arc : ∀ d : G.Dart, Path (pos d.fst) (pos d.snd)
  /-- The reversed dart is drawn as the reversed path. -/
  arc_symm : ∀ d : G.Dart, arc d.symm = (arc d).symm
  /-- Each path is injective. -/
  arc_injective : ∀ d : G.Dart, Function.Injective (arc d)
  /-- The interior of each path meets no vertex. -/
  arc_avoid : ∀ (d : G.Dart) (t : unitInterval), 0 < t → t < 1 → ∀ v, arc d t ≠ pos v
  /-- The interiors of the paths of distinct edges are disjoint. -/
  arc_disjoint : ∀ d e : G.Dart, d.edge ≠ e.edge → ∀ s t : unitInterval, 0 < s → s < 1 →
    arc d s ≠ arc e t

/-- A graph is *toroidal* if it has a crossing-free drawing on the torus
$\mathbb{R}^2 / \mathbb{Z}^2$. -/
def IsToroidal (G : SimpleGraph V) : Prop :=
  Nonempty (Drawing G (UnitAddTorus (Fin 2)))

/--
**Grünbaum–Nash-Williams conjecture.**

Every finite $4$-connected toroidal graph has a Hamiltonian cycle. Grünbaum [Gr70] and
Nash-Williams [NW73] conjectured this. It is proved in [Gu26].
-/
@[category research solved, AMS 5, formal_proof using lean4 at
  "https://palomar-registry.org/entry.html?id=PALOMAR-2026-12-16-000051"]
theorem grunbaum_nash_williams_conjecture [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    (hG : G.IsKConnected 4) (hT : IsToroidal G) : G.IsHamiltonian := by
  sorry

/-- A spanning subgraph of a toroidal graph is toroidal. -/
@[category API, AMS 5]
theorem IsToroidal.mono {G H : SimpleGraph V} (h : G ≤ H) (hH : IsToroidal H) :
    IsToroidal G := by
  obtain ⟨D⟩ := hH
  exact ⟨{
    pos := D.pos
    pos_injective := D.pos_injective
    arc := fun d => D.arc ⟨d.toProd, h d.adj⟩
    arc_symm := fun d => D.arc_symm ⟨d.toProd, h d.adj⟩
    arc_injective := fun d => D.arc_injective ⟨d.toProd, h d.adj⟩
    arc_avoid := fun d => D.arc_avoid ⟨d.toProd, h d.adj⟩
    arc_disjoint := fun d e => D.arc_disjoint ⟨d.toProd, h d.adj⟩ ⟨e.toProd, h e.adj⟩ }⟩

end GrunbaumNashWilliamsConjecture
