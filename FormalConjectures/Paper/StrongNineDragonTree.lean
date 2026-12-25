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
# The Strong Nine Dragon Tree Conjecture

*References:*
* [MORZ12] M. Montassier, P. Ossona de Mendez, A. Raspaud, and X. Zhu, *Decomposing a graph into
  forests*, Journal of Combinatorial Theory, Series B **102** (2012), 38–52.
* [JY17] H. Jiang and D. Yang, *Decomposing a graph into forests: the nine dragon tree conjecture
  is true*, Combinatorica **37** (2017), 1125–1137.
* [MM24] S. Mies and B. Moore, *An Approximate Version of the Strong Nine Dragon Tree Conjecture*,
  arXiv:2406.05022 (2024).

The fractional arboricity of a finite graph $G$ is
$$\gamma_f(G) = \max_{\substack{H \subseteq G \\ |V(H)| \ge 2}} \frac{|E(H)|}{|V(H)| - 1}.$$
Nash-Williams's theorem shows that $G$ decomposes into $k$ forests iff $\gamma_f(G) \le k$, and
the Nine Dragon Tree Theorem (proved by Jiang and Yang, 2017) shows that if
$\gamma_f(G) \le k + \frac{d}{k + d + 1}$ for positive integers $k, d$, then $E(G)$ partitions into
$k + 1$ forests where one forest has maximum degree at most $d$.

The **Strong Nine Dragon Tree Conjecture** (Montassier, Ossona de Mendez, Raspaud, and Zhu, 2012)
strengthens this by asserting that under the same bound $\gamma_f(G) \le k + \frac{d}{k + d + 1}$,
one of the $k + 1$ forests can be chosen so that every connected component has at most $d$ edges.
It is known for $d \le 2(k + 1)$ and remains open in general.

The sources state the conjecture for finite loopless multigraphs, which may have parallel edges.
This file formalizes its specialization to finite simple graphs.
-/

@[expose] public section

open SimpleGraph

namespace StrongNineDragonTree

variable {V : Type*}

/-- A finite graph `G` has fractional arboricity at most `q` if every induced subgraph on at
least two vertices has at most `q * (|S| - 1)` edges. (Maximizing over induced subgraphs equals
maximizing over all subgraphs with at least two vertices.) -/
noncomputable def HasBoundedFractionalArboricity [Fintype V] (G : SimpleGraph V) (q : ℚ) : Prop :=
  open Classical in
  ∀ S : Finset V, 2 ≤ S.card →
    ((G.induce (S : Set V)).edgeFinset.card : ℚ) / ((S.card : ℚ) - 1) ≤ q

/-- The number of edges of a finite graph `F` lying in a given connected component `C`. -/
noncomputable def componentEdgeCount [Fintype V] (F : SimpleGraph V)
    (C : F.ConnectedComponent) : ℕ :=
  open Classical in
  (F.edgeFinset.filter (fun e => ∀ v ∈ e, F.connectedComponentMk v = C)).card

/-- A finite graph `G` admits a strong `(k, d)`-Nine Dragon Tree decomposition if `E(G)` can be
partitioned into `k + 1` pairwise edge-disjoint forests `F 0, ..., F (k - 1), F₀` such that every
connected component of `F₀` has at most `d` edges. -/
def IsStrongNDTDecomposition [Fintype V] (G : SimpleGraph V) (k d : ℕ) : Prop :=
  ∃ (F : Fin k → SimpleGraph V) (F₀ : SimpleGraph V),
    (∀ i, (F i).IsAcyclic) ∧
    F₀.IsAcyclic ∧
    Pairwise (fun i j => Disjoint (F i) (F j)) ∧
    (∀ i, Disjoint F₀ (F i)) ∧
    G = F₀ ⊔ ⨆ i, F i ∧
    ∀ C : F₀.ConnectedComponent, componentEdgeCount F₀ C ≤ d

/--
**Strong Nine Dragon Tree Conjecture** (Montassier, Ossona de Mendez, Raspaud, and Zhu, 2012),
finite simple-graph case:
For every finite simple graph $G$ and all positive integers $k, d \ge 1$, if the fractional arboricity
satisfies $\gamma_f(G) \le k + \frac{d}{k + d + 1}$, then $E(G)$ partitions into $k + 1$ forests
such that every connected component of one of the forests has at most $d$ edges.
-/
@[category research open, AMS 5]
theorem strong_nine_dragon_tree_conjecture
    [Fintype V] (G : SimpleGraph V) (k d : ℕ) (hk : 1 ≤ k) (hd : 1 ≤ d)
    (hγ : HasBoundedFractionalArboricity G ((k : ℚ) + (d : ℚ) / ((k : ℚ) + (d : ℚ) + 1))) :
    IsStrongNDTDecomposition G k d := by
  sorry

/-- Monotonicity of strong NDT decompositions in the component edge bound `d`. -/
@[category API, AMS 5]
theorem isStrongNDTDecomposition_mono [Fintype V] {G : SimpleGraph V} {k d₁ d₂ : ℕ}
    (h : IsStrongNDTDecomposition G k d₁) (hd : d₁ ≤ d₂) :
    IsStrongNDTDecomposition G k d₂ := by
  rcases h with ⟨F, F₀, hF, hF₀, hpair, hdisj, hEq, hcomp⟩
  exact ⟨F, F₀, hF, hF₀, hpair, hdisj, hEq, fun C => (hcomp C).trans hd⟩

/-- The empty graph `⊥` has `0` edges in every connected component. -/
@[category API, AMS 5]
theorem componentEdgeCount_bot [Fintype V] (C : (⊥ : SimpleGraph V).ConnectedComponent) :
    componentEdgeCount (⊥ : SimpleGraph V) C = 0 := by
  classical
  simp [componentEdgeCount]

/-- Upper bound on `componentEdgeCount` from any finite set containing all edges of `F`. -/
@[category API, AMS 5]
theorem componentEdgeCount_le_card [Fintype V] (F : SimpleGraph V) (C : F.ConnectedComponent)
    (t : Finset (Sym2 V)) (ht : ∀ e ∈ F.edgeSet, e ∈ t) :
    componentEdgeCount F C ≤ t.card := by
  classical
  unfold componentEdgeCount
  refine le_trans (Finset.card_le_card (Finset.filter_subset _ _)) ?_
  refine Finset.card_le_card fun e he => ht e ?_
  exact SimpleGraph.mem_edgeFinset.mp he

/-- The empty graph `⊥` admits a strong `(k, d)`-NDT decomposition for all `k, d`. -/
@[category test, AMS 5]
theorem isStrongNDTDecomposition_bot [Fintype V] (k d : ℕ) :
    IsStrongNDTDecomposition (⊥ : SimpleGraph V) k d := by
  refine ⟨fun _ => ⊥, ⊥, fun _ => SimpleGraph.isAcyclic_bot, SimpleGraph.isAcyclic_bot,
    fun _ _ _ => disjoint_bot_left, fun _ => disjoint_bot_left, ?_, ?_⟩
  · simp
  · intro C
    simp [componentEdgeCount_bot]

/-- Every forest (acyclic graph) admits a strong `(k, d)`-NDT decomposition for all `k ≥ 1`
and `d : ℕ`, by placing the entire forest in `F 0` and leaving `F₀ = ⊥`. -/
@[category test, AMS 5]
theorem isStrongNDTDecomposition_of_isAcyclic [Fintype V] {G : SimpleGraph V}
    (hG : G.IsAcyclic) {k : ℕ} (hk : 1 ≤ k) (d : ℕ) :
    IsStrongNDTDecomposition G k d := by
  classical
  let i₀ : Fin k := ⟨0, hk⟩
  let F : Fin k → SimpleGraph V := fun i => if i = i₀ then G else ⊥
  refine ⟨F, ⊥, ?_, SimpleGraph.isAcyclic_bot, ?_, fun _ => disjoint_bot_left, ?_, ?_⟩
  · intro i
    dsimp [F]
    split_ifs
    · exact hG
    · exact SimpleGraph.isAcyclic_bot
  · intro i j hij
    dsimp [F]
    split_ifs with hi hj
    · exact absurd (hi.trans hj.symm) hij
    · exact disjoint_bot_right
    · exact disjoint_bot_left
    · exact disjoint_bot_left
  · rw [bot_sup_eq]
    apply le_antisymm
    · exact le_iSup_of_le i₀ (by simp [F])
    · refine iSup_le fun i => ?_
      dsimp [F]
      split_ifs <;> simp
  · intro C
    simp [componentEdgeCount_bot]

/-- The complete graph `K₃` decomposes into `2` forests where one forest (`F₀`) consists of a
single edge, giving a strong `(1, 1)`-NDT decomposition. -/
@[category test, AMS 5]
theorem completeGraph_fin3_strong_ndt :
    IsStrongNDTDecomposition (⊤ : SimpleGraph (Fin 3)) 1 1 := by
  classical
  let F₀ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 2)}
  let F₁ : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s((0 : Fin 3), 1), s((1 : Fin 3), 2)}
  have hF₀_acyc : F₀.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd := hc.support_nodup
    cases c with
    | nil => simp at hlen
    | cons h1 c1 =>
      cases c1 with
      | nil => simp at hlen
      | cons h2 c2 =>
        cases c2 with
        | nil => simp at hlen
        | cons h3 c3 =>
          simp only [F₀, SimpleGraph.fromEdgeSet_adj, Set.mem_singleton_iff, Sym2.eq_iff] at h1 h2 h3
          rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
            rcases h2 with ⟨h2a, h2b⟩ | ⟨h2a, h2b⟩ <;>
            simp_all [SimpleGraph.Walk.support_cons]
  have hF₁_acyc : F₁.IsAcyclic := by
    intro v c hc
    have hlen : 3 ≤ c.length := hc.three_le_length
    have hnd := hc.support_nodup
    cases c with
    | nil => simp at hlen
    | cons h1 c1 =>
      cases c1 with
      | nil => simp at hlen
      | cons h2 c2 =>
        cases c2 with
        | nil => simp at hlen
        | cons h3 c3 =>
          have hmem := c3.start_mem_support
          simp only [F₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
            Sym2.eq_iff] at h1 h2 h3
          rcases h1 with ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩ <;>
            rcases h2 with ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩ | ⟨⟨h2a, h2b⟩ | ⟨h2a, h2b⟩⟩ <;>
            rcases h3 with ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩⟩ | ⟨⟨h3a, h3b⟩ | ⟨h3a, h3b⟩⟩ <;>
            simp_all [SimpleGraph.Walk.support_cons]
  refine ⟨fun _ => F₁, F₀, fun _ => hF₁_acyc, hF₀_acyc, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact absurd (Subsingleton.elim i j) hij
  · intro _
    rw [disjoint_iff]
    ext u v
    simp only [SimpleGraph.inf_adj, SimpleGraph.bot_adj, F₀, F₁, SimpleGraph.fromEdgeSet_adj,
      Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff]
    fin_cases u <;> fin_cases v <;> decide
  · ext u v
    simp only [SimpleGraph.top_adj, SimpleGraph.sup_adj, SimpleGraph.iSup_adj,
      F₀, F₁, SimpleGraph.fromEdgeSet_adj, Set.mem_insert_iff, Set.mem_singleton_iff,
      Sym2.eq_iff, exists_const]
    fin_cases u <;> fin_cases v <;> decide
  · intro C
    refine (componentEdgeCount_le_card F₀ C {s((0 : Fin 3), 2)} ?_).trans (by simp)
    intro e he
    rw [SimpleGraph.edgeSet_fromEdgeSet] at he
    simpa using he.1

end StrongNineDragonTree
