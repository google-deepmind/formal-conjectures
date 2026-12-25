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
# The Lovász–Woodall conjecture

*References:*
* [Wikipedia](https://en.wikipedia.org/wiki/Lov%C3%A1sz%E2%80%93Woodall_conjecture)
* [Lo74] Lovász, L. (1974). "Problem 5." *Period. Math. Hungar.* 4, p. 82.
* [Wo77] Woodall, D. R. (1977). "Circuits containing specified edges."
  *J. Combin. Theory Ser. B* 22, pp. 274--278.
* [Ka02] Kawarabayashi, K. (2002). "One or two disjoint circuits cover independent edges.
  Lovász-Woodall conjecture." *J. Combin. Theory Ser. B* 84, pp. 1--44.
-/

@[expose] public section

open SimpleGraph

namespace LovaszWoodallConjecture

variable {V : Type*}

/-- A finite set of edges of $G$ is **independent** if no two of its edges share a vertex. -/
def IsIndependentEdgeSet (G : SimpleGraph V) (L : Finset (Sym2 V)) : Prop :=
  (∀ e ∈ L, e ∈ G.edgeSet) ∧
    ∀ e ∈ L, ∀ f ∈ L, e ≠ f → ∀ v, v ∈ e → v ∉ f

/-- $L$ is an **edge cut** of $G$ if there is a nonempty proper set $A$ of vertices such that
$L$ is exactly the set of edges of $G$ with one end in $A$ and the other end outside $A$. -/
def IsEdgeCut (G : SimpleGraph V) (L : Finset (Sym2 V)) : Prop :=
  ∃ A : Set V, A.Nonempty ∧ A ≠ Set.univ ∧
    ∀ u v, s(u, v) ∈ L ↔ G.Adj u v ∧ ¬ (u ∈ A ↔ v ∈ A)

/-- The cycle $c$ **contains** every edge of $L$. -/
def CycleContains (G : SimpleGraph V) (c : G.Cycle) (L : Finset (Sym2 V)) : Prop :=
  ∀ e ∈ L, e ∈ c.edges

/--
**The Lovász–Woodall conjecture** (Lovász 1974, Woodall 1977).

If $G$ is a $k$-connected graph and $L$ is a set of $k$ independent edges of $G$, then $G$ has a
cycle containing every edge of $L$, unless $k$ is odd and $L$ is an edge cut of $G$.

The case $k = 2$ follows from Menger's theorem, and the cases $k \le 5$ are known. Kawarabayashi
announced a proof, but the full proof has not been published, and the conjecture is still listed
as open.
-/
@[category research open, AMS 5]
theorem lovasz_woodall_conjecture {V : Type} [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hG : G.IsKConnected k) (L : Finset (Sym2 V)) (hL : L.card = k)
    (hind : IsIndependentEdgeSet G L) (hexc : ¬ (Odd k ∧ IsEdgeCut G L)) :
    ∃ c : G.Cycle, CycleContains G c L := by
  sorry

/-- The two opposite edges of the $4$-cycle are independent. -/
@[category test, AMS 5]
theorem independent_opposite_edges_cycleGraph_four :
    IsIndependentEdgeSet (cycleGraph 4) {s(0, 1), s(2, 3)} := by
  constructor
  · intro e he
    simp only [Finset.mem_insert, Finset.mem_singleton] at he
    rcases he with rfl | rfl <;> decide
  · decide

/-- Two adjacent edges of the $4$-cycle are not independent. -/
@[category test, AMS 5]
theorem not_independent_adjacent_edges_cycleGraph_four :
    ¬ IsIndependentEdgeSet (cycleGraph 4) {s(0, 1), s(1, 2)} := by
  intro h
  exact h.2 s(0, 1) (by decide) s(1, 2) (by decide) (by decide) 1 (by decide) (by decide)

/-- The two opposite edges of the $4$-cycle form an edge cut: they are exactly the edges
between $\{0, 3\}$ and $\{1, 2\}$. -/
@[category test, AMS 5]
theorem edgeCut_opposite_edges_cycleGraph_four :
    IsEdgeCut (cycleGraph 4) {s(0, 1), s(2, 3)} := by
  refine ⟨{0, 3}, ⟨0, by simp⟩, ?_, ?_⟩
  · intro h
    have : (1 : Fin 4) ∈ ({0, 3} : Set (Fin 4)) := h ▸ Set.mem_univ _
    simp at this
  · decide

end LovaszWoodallConjecture
