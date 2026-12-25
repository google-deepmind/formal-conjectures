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
# The three 4-flows conjecture

*References:*
* [Open Problem Garden, The three 4-flows conjecture]
  (http://www.openproblemgarden.org/op/three_4_flows_conjecture)
* [J84] F. Jaeger, *On circular flows in graphs*, Finite and Infinite Sets, Colloq. Math. Soc.
  János Bolyai 37, North-Holland, 1984, pp. 391--402.
-/

@[expose] public section

open SimpleGraph

namespace ThreeFourFlowsConjecture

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

/--
**The three 4-flows conjecture** (DeVos).

For every finite graph $G$ with no bridge, there exist three pairwise disjoint sets
$A_1, A_2, A_3 \subseteq E(G)$ with $A_1 \cup A_2 \cup A_3 = E(G)$ such that
$G \setminus A_i$ has a nowhere-zero $4$-flow for each $1 \le i \le 3$.

A graph has a nowhere-zero $4$-flow if and only if its edge set can be covered by three disjoint
sets $A_1, A_2, A_3$ such that each $G \setminus A_i$ has a nowhere-zero $2$-flow, so the
conjecture holds for graphs with a nowhere-zero $4$-flow, and in particular for $4$-edge-connected
graphs and $3$-edge-colourable cubic graphs. The conjecture follows from the Petersen colouring
conjecture and implies the orientable cycle four cover conjecture.
-/
@[category research open, AMS 5]
theorem three_four_flows_conjecture :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V), G.IsBridgeless →
      ∃ A : Fin 3 → Set (Sym2 V),
        (∀ i, A i ⊆ G.edgeSet) ∧
        (∀ i j, i ≠ j → Disjoint (A i) (A j)) ∧
        (⋃ i, A i) = G.edgeSet ∧
        ∀ i, HasNowhereZeroFlow (G.deleteEdges (A i)) 4 := by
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

/-- The triangle $K_3$ admits a nowhere-zero $4$-flow. -/
@[category test, AMS 5]
theorem hasNowhereZeroFlow_four_cycleGraph_three : HasNowhereZeroFlow (cycleGraph 3) 4 := by
  obtain ⟨f, hf⟩ := hasNowhereZeroFlow_three_cycleGraph_three
  exact ⟨f, hf.skew, hf.support, hf.ne_zero, fun u v h => lt_of_lt_of_le (hf.abs_lt u v h) (by norm_num),
    hf.conservation⟩

/-- The triangle $K_3$ is bridgeless. -/
@[category test, AMS 5]
theorem isBridgeless_cycleGraph_three : (cycleGraph 3).IsBridgeless := by
  intro e he
  induction e using Sym2.ind with
  | h u v =>
  rw [SimpleGraph.mem_edgeSet] at he
  rw [SimpleGraph.isBridge_iff, not_not, SimpleGraph.reachable_deleteEdges_iff_exists_walk]
  fin_cases u <;> fin_cases v
  · exact absurd he (by decide)
  · refine ⟨Walk.cons (show (cycleGraph 3).Adj 0 2 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 2 1 by decide) Walk.nil), ?_⟩
    simp [Walk.edges]
  · refine ⟨Walk.cons (show (cycleGraph 3).Adj 0 1 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 1 2 by decide) Walk.nil), ?_⟩
    simp [Walk.edges]
  · refine ⟨Walk.cons (show (cycleGraph 3).Adj 1 2 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 2 0 by decide) Walk.nil), ?_⟩
    simp [Walk.edges]
  · exact absurd he (by decide)
  · refine ⟨Walk.cons (show (cycleGraph 3).Adj 1 0 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 0 2 by decide) Walk.nil), ?_⟩
    simp [Walk.edges]
  · refine ⟨Walk.cons (show (cycleGraph 3).Adj 2 1 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 1 0 by decide) Walk.nil), ?_⟩
    simp [Walk.edges]
  · refine ⟨Walk.cons (show (cycleGraph 3).Adj 2 0 by decide)
      (Walk.cons (show (cycleGraph 3).Adj 0 1 by decide) Walk.nil), ?_⟩
    simp [Walk.edges]
  · exact absurd he (by decide)

/-- A nowhere-zero $k$-flow is also a nowhere-zero $m$-flow for $k \le m$. -/
@[category API, AMS 5]
theorem HasNowhereZeroFlow.mono [Fintype V] {G : SimpleGraph V} {k m : ℕ}
    (h : HasNowhereZeroFlow G k) (hkm : k ≤ m) : HasNowhereZeroFlow G m := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f, hf.skew, hf.support, hf.ne_zero,
    fun u v huv => lt_of_lt_of_le (hf.abs_lt u v huv) (by exact_mod_cast hkm), hf.conservation⟩

end ThreeFourFlowsConjecture
