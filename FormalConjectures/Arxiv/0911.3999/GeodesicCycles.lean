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
# Geodesic cycles and Tutte's theorem

*References:*
* [Open Problem Garden, Geodesic cycles and Tutte's Theorem]
  (http://www.openproblemgarden.org/node/500)
* [GS09] Georgakopoulos, A. and Sprüssel, P. (2009). "Geodetic topological cycles in locally
  finite graphs." *Electron. J. Combin.* 16, R144.
  [Problem 3](https://arxiv.org/pdf/0911.3999#page=15), Section 5.
* [T63] Tutte, W. T. (1963). "How to draw a graph." *Proc. London Math. Soc.* 13, pp. 743--768.
-/

@[expose] public section

open SimpleGraph

namespace GeodesicCycles

variable {V : Type*}

/-- The length of a walk with respect to an edge-length function $\ell$. -/
def walkLength (ℓ : Sym2 V → ℝ) {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : ℝ :=
  (p.edges.map ℓ).sum

/-- A cycle $c$ is **$\ell$-geodesic** if for every two distinct vertices $x$ and $y$ on $c$,
no $x$-$y$ walk in $G$ is shorter, with respect to $\ell$, than both $x$-$y$ arcs of $c$. -/
def IsGeodesicCycle [DecidableEq V] (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) {v : V}
    (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ x ∈ c.support, ∀ y ∈ c.support, x ≠ y →
    ∀ (hx : x ∈ c.support) (hy : y ∈ (c.rotate x hx).support) (q : G.Walk x y),
      min (walkLength ℓ ((c.rotate x hx).takeUntil y hy))
          (walkLength ℓ ((c.rotate x hx).dropUntil y hy)) ≤ walkLength ℓ q

/-- A cycle is **peripheral** if it is induced and the set of vertices not on the cycle is
either empty or induces a connected subgraph. -/
def IsPeripheralCycle [Fintype V] (G : SimpleGraph V) {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ c.IsChordless ∧
    ((∀ w, w ∈ c.support) ∨ (G.induce {w | w ∉ c.support}).Connected)

/--
**Geodesic cycles and Tutte's theorem** (Georgakopoulos--Sprüssel).
See [Problem 3](https://arxiv.org/pdf/0911.3999#page=15) of [GS09].

If $G$ is a $3$-connected finite graph, is there an assignment of positive lengths
$\ell : E(G) \to \mathbb{R}^+$ to the edges of $G$ such that every $\ell$-geodesic cycle is
peripheral?

For every finite graph and every assignment of positive edge lengths, the $\ell$-geodesic
cycles generate the cycle space [GS09]. A positive answer would therefore give a new proof of
Tutte's theorem that the peripheral cycles of a $3$-connected finite graph generate its cycle
space [T63].
-/
@[category research open, question, AMS 5]
theorem geodesic_cycles_and_tutte :
    ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V), G.IsKConnected 3 →
      ∃ ℓ : Sym2 V → ℝ, (∀ e ∈ G.edgeSet, 0 < ℓ e) ∧
        ∀ (v : V) (c : G.Walk v v), IsGeodesicCycle G ℓ c → IsPeripheralCycle G c := by
  sorry

/-- The length of the trivial walk, for any edge lengths, is $0$. -/
@[category test, AMS 5]
theorem walkLength_nil (G : SimpleGraph V) (ℓ : Sym2 V → ℝ) (v : V) :
    walkLength ℓ (Walk.nil : G.Walk v v) = 0 := by
  simp [walkLength]

/-- The triangle $0 \to 1 \to 2 \to 0$ is a cycle of $K_3$. -/
@[category test, AMS 5]
theorem triangle_isCycle :
    (Walk.cons (show (completeGraph (Fin 3)).Adj 0 1 by decide)
      (Walk.cons (show (completeGraph (Fin 3)).Adj 1 2 by decide)
        (Walk.cons (show (completeGraph (Fin 3)).Adj 2 0 by decide) Walk.nil))).IsCycle := by
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · simp [Walk.isTrail_def]
  · simp
  · decide

/-- The complete graph $K_4$ is $3$-connected. -/
@[category test, AMS 5]
theorem isKConnected_three_completeGraph_four : (completeGraph (Fin 4)).IsKConnected 3 := by
  constructor
  · decide
  · intro S hS
    rw [connected_iff]
    constructor
    · intro a b
      by_cases hab : a = b
      · subst hab; rfl
      · exact Adj.reachable (by
          simp only [induce_adj, completeGraph_eq_top, top_adj]
          exact fun h => hab (Subtype.ext h))
    · obtain ⟨x, hx⟩ : ∃ x : Fin 4, x ∉ S := by
        by_contra h
        push Not at h
        have : S = Finset.univ := Finset.eq_univ_of_forall h
        subst this
        simp at hS
      exact ⟨⟨x, hx⟩⟩

end GeodesicCycles
