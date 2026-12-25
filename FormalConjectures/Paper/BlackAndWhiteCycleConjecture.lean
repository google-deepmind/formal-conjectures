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
# The black and white cycle conjecture

*References:*
* [Open Problem Garden, Black and White Cycle Conjecture]
  (http://www.openproblemgarden.org/op/black_and_white_cycle_conjecture)
* [Open Problem Garden, 3-Edge-Coloring Conjecture]
  (http://www.openproblemgarden.org/op/3_edge_coloring_conjecture)
-/

@[expose] public section

open SimpleGraph

namespace BlackAndWhiteCycleConjecture

variable {V : Type*}

/-- A skew-symmetric integer function `f : V → V → ℤ` is a **nowhere-zero `k`-flow** on a
finite simple graph `G` if it vanishes on non-edges, takes nonzero values strictly bounded in
absolute value by `k` on every edge, and satisfies Kirchhoff's conservation law at every
vertex. -/
structure IsNowhereZeroFlow [Fintype V] (G : SimpleGraph V) (k : ℕ) (f : V → V → ℤ) : Prop where
  /-- Flow values are antisymmetric: reversing an edge negates the flow. -/
  skew : ∀ u v, f u v = -f v u
  /-- Flow is supported on the edges of `G`. -/
  support : ∀ u v, ¬ G.Adj u v → f u v = 0
  /-- Flow is nonzero on every edge of `G`. -/
  ne_zero : ∀ u v, G.Adj u v → f u v ≠ 0
  /-- On every edge of `G`, the flow magnitude is strictly less than `k`. -/
  abs_lt : ∀ u v, G.Adj u v → |f u v| < k
  /-- Kirchhoff's conservation law: net flow out of every vertex is zero. -/
  conservation : ∀ v, ∑ u : V, f v u = 0

/-- A finite simple graph `G` **has a nowhere-zero `k`-flow** if there exists a function
`f : V → V → ℤ` satisfying `IsNowhereZeroFlow G k f`. -/
def HasNowhereZeroFlow [Fintype V] (G : SimpleGraph V) (k : ℕ) : Prop :=
  ∃ f : V → V → ℤ, IsNowhereZeroFlow G k f

/-- An edge `e` of `G` is **white** if `G - e` still has a nowhere-zero $4$-flow, and
**black** if it does not. -/
def IsWhiteEdge [Fintype V] (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  HasNowhereZeroFlow (G.deleteEdges {e}) 4

/-- A cycle of `G` is **white** (respectively **black**) if all of its edges are white
(respectively black). -/
def IsWhiteCycle [Fintype V] (G : SimpleGraph V) {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ e ∈ c.edges, IsWhiteEdge G e

/-- A cycle of `G` is **black** if none of its edges is white, i.e. deleting any one of its
edges destroys every nowhere-zero $4$-flow. -/
def IsBlackCycle [Fintype V] (G : SimpleGraph V) {v : V} (c : G.Walk v v) : Prop :=
  c.IsCycle ∧ ∀ e ∈ c.edges, ¬ IsWhiteEdge G e

/--
**The black and white cycle conjecture** (Hoffmann-Ostenhof, 2026).

Let $G$ be a finite cubic graph with a nowhere-zero $4$-flow. Colour an edge $e \in E(G)$ black
if $G - e$ has no nowhere-zero $4$-flow, and white if $G - e$ has a nowhere-zero $4$-flow. Then
$G$ contains a white cycle but no black cycle.

Here a cycle is a connected $2$-regular subgraph, and a cycle is black (white) if each of its
edges is black (white). The conjecture is related to Hoffmann-Ostenhof's $3$-edge-colouring
conjecture, which asserts that every cubic graph with a nowhere-zero $4$-flow has an edge $e$
such that $G - e$ still has a nowhere-zero $4$-flow.
-/
@[category research open, AMS 5]
theorem black_and_white_cycle_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj], G.IsRegularOfDegree 3 →
      HasNowhereZeroFlow G 4 →
        (∃ (v : V) (c : G.Walk v v), IsWhiteCycle G c) ∧
          ∀ (v : V) (c : G.Walk v v), ¬ IsBlackCycle G c := by
  sorry

/-- The triangle $K_3$ admits a nowhere-zero $3$-flow: direct its cycle and send flow $1$ along
each edge. -/
@[category test, AMS 5]
theorem hasNowhereZeroFlow_three_cycleGraph_three : HasNowhereZeroFlow (cycleGraph 3) 3 := by
  refine ⟨fun u v => if u = v then 0 else if (v.val + 3 - u.val) % 3 = 1 then 1 else -1,
    ?_, ?_, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide
  · decide
  · decide

/-- A nowhere-zero $k$-flow is also a nowhere-zero $m$-flow for $k \le m$. -/
@[category API, AMS 5]
theorem HasNowhereZeroFlow.mono [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    (h : HasNowhereZeroFlow G k) (hkm : k ≤ m) : HasNowhereZeroFlow G m := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.skew, hf.support, hf.ne_zero,
    fun u v huv => lt_of_lt_of_le (hf.abs_lt u v huv) (by exact_mod_cast hkm), hf.conservation⟩

/-- The triangle $K_3$ admits a nowhere-zero $4$-flow. -/
@[category test, AMS 5]
theorem hasNowhereZeroFlow_four_cycleGraph_three : HasNowhereZeroFlow (cycleGraph 3) 4 :=
  hasNowhereZeroFlow_three_cycleGraph_three.mono (by norm_num)

/-- The complete graph $K_4$ is cubic. -/
@[category test, AMS 5]
theorem isRegularOfDegree_three_completeGraph_four : (⊤ : SimpleGraph (Fin 4)).IsRegularOfDegree 3 := by
  rw [SimpleGraph.IsRegularOfDegree]
  decide

/-- Deleting an edge of the triangle leaves a graph with no nowhere-zero $4$-flow, because the
two remaining edges meet a degree-one vertex. So every edge of $K_3$ is black. -/
@[category test, AMS 5]
theorem not_isWhiteEdge_cycleGraph_three : ¬ IsWhiteEdge (cycleGraph 3) s(0, 1) := by
  rintro ⟨f, hf⟩
  have h02 : ((cycleGraph 3).deleteEdges {s(0, 1)}).Adj 0 2 := by
    rw [SimpleGraph.deleteEdges_adj]
    decide
  have hcons := hf.conservation 0
  have hsum : ∑ u : Fin 3, f 0 u = f 0 2 := by
    rw [Fin.sum_univ_three]
    have h00 : f 0 0 = 0 := hf.support 0 0 (by simp)
    have h01 : f 0 1 = 0 := hf.support 0 1 (by
      rw [SimpleGraph.deleteEdges_adj]
      decide)
    rw [h00, h01]
    simp
  rw [hsum] at hcons
  exact hf.ne_zero 0 2 h02 hcons

end BlackAndWhiteCycleConjecture
