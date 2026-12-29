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
# Thomassen's conjecture on subgraphs of large average degree and large girth

Thomassen [Th83] conjectured that every graph of sufficiently large average degree contains a
subgraph of large average degree and large girth. Every graph has a bipartite subgraph with at
least half of its edges, which settles girth greater than $3$. Kühn and Osthus [KO04] proved the
conjecture for girth greater than $5$. The case of girth greater than $6$ is open [DM24]. The
conjecture holds for regular graphs, as observed by Alon [KO04], and for graphs whose maximum
degree is bounded by a suitable function of the average degree [DR11].

*References:*
* [Open Problem Garden](https://www.openproblemgarden.org/op/subgraph_of_large_average_degree_and_large_average_degree)
* [Th83] Thomassen, C. (1983). "Girth in graphs." *J. Combin. Theory Ser. B* 35, pp. 129--141.
* [KO04] Kühn, D. and Osthus, D. (2004). "Every graph of sufficiently large average degree
  contains a $C_4$-free subgraph of large average degree." *Combinatorica* 24, pp. 155--162.
* [DR11] Dellamonica, D. and Rödl, V. (2011). "A note on Thomassen's conjecture."
  *J. Combin. Theory Ser. B* 101, pp. 509--515.
* [DM24] Du, X. and McCarty, R. (2024). "A survey of degree-boundedness."
  [arXiv:2403.05737](https://arxiv.org/abs/2403.05737)
-/

@[expose] public section

open SimpleGraph

namespace ThomassenGirthConjecture

open scoped Classical in
/-- `G` has a subgraph of average degree at least `k` and girth greater than `g`. An acyclic
subgraph has infinite girth. For `0 < k` the subgraph has a vertex, since the average degree of
the empty graph is `0`. -/
def HasDenseSubgraphOfLargeGirth {V : Type*} [Fintype V] (G : SimpleGraph V) (g k : ℕ) : Prop :=
  ∃ H : G.Subgraph, (k : ℚ) ≤ H.coe.averageDegree ∧ (g : ℕ∞) < H.coe.egirth

/--
**Thomassen's conjecture** [Th83]. For all positive integers $g$ and $k$ there is an integer $d$
such that every finite graph of average degree at least $d$ contains a subgraph of average degree
at least $k$ and girth greater than $g$.
-/
@[category research open, AMS 5]
theorem thomassen_girth_conjecture (g k : ℕ) (hg : 0 < g) (hk : 0 < k) :
    ∃ d : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (d : ℚ) ≤ G.averageDegree → HasDenseSubgraphOfLargeGirth G g k := by
  sorry

/-- The first open case: for every positive integer $k$, every finite graph of sufficiently large
average degree contains a subgraph of average degree at least $k$ and girth greater than $6$. -/
@[category research open, AMS 5]
theorem thomassen_girth_conjecture.variants.six (k : ℕ) (hk : 0 < k) :
    ∃ d : ℕ, ∀ (V : Type) [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      (d : ℚ) ≤ G.averageDegree → HasDenseSubgraphOfLargeGirth G 6 k := by
  sorry

/-- Isomorphic graphs have the same average degree. -/
@[category API, AMS 5]
theorem averageDegree_eq_of_iso {V W : Type*} [Fintype V] [DecidableEq V] [Fintype W]
    [DecidableEq W] {G : SimpleGraph V} [DecidableRel G.Adj] {H : SimpleGraph W}
    [DecidableRel H.Adj] (e : G ≃g H) : G.averageDegree = H.averageDegree := by
  unfold SimpleGraph.averageDegree
  rw [Fintype.card_congr e.toEquiv]
  congr 1
  exact Fintype.sum_equiv e.toEquiv _ _ fun v => by
    exact_mod_cast (e.degree_eq v).symm

/-- Every cycle has length at least $3$, so for $g \le 2$ the graph itself is a witness and
$d = k$ suffices. -/
@[category test, AMS 5]
theorem hasDenseSubgraphOfLargeGirth_of_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {g k : ℕ} (hg : g ≤ 2)
    (hk : (k : ℚ) ≤ G.averageDegree) : HasDenseSubgraphOfLargeGirth G g k := by
  classical
  refine ⟨⊤, hk.trans_eq ?_, ?_⟩
  · rw [← averageDegree_eq_of_iso (Subgraph.topIso (G := G))]
    congr!
  · refine lt_of_lt_of_le ?_ three_le_egirth
    exact_mod_cast Nat.lt_succ_of_le hg

/-- A graph without edges has no subgraph of positive average degree. -/
@[category test, AMS 5]
theorem not_hasDenseSubgraphOfLargeGirth_bot {V : Type*} [Fintype V] {g k : ℕ} (hk : 0 < k) :
    ¬ HasDenseSubgraphOfLargeGirth (⊥ : SimpleGraph V) g k := by
  classical
  rintro ⟨H, h, -⟩
  have h0 : H.coe.averageDegree = 0 := by
    have : ∀ v, H.coe.degree v = 0 := fun v => by
      rw [degree_eq_zero_iff_notMem_support]
      rintro ⟨w, hw⟩
      exact H.adj_sub hw
    unfold SimpleGraph.averageDegree
    rw [Finset.sum_eq_zero, zero_div]
    exact fun v _ => Nat.cast_eq_zero.mpr (by convert this v)
  rw [h0] at h
  exact absurd (by exact_mod_cast h : k ≤ 0) (by omega)

end ThomassenGirthConjecture
