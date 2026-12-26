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
# The independent spanning trees conjecture

Two spanning trees with the same root $r$ are *independent* if, for every vertex $v \ne r$, the
paths from $r$ to $v$ in the two trees are different and have only $r$ and $v$ in common.
Zehavi and Itai conjectured that every $k$-connected graph has $k$ pairwise independent spanning
trees rooted at any prescribed vertex. This would strengthen Menger's theorem.

*References:*
- [ZeIt89] Zehavi, Avram and Itai, Alon, *Three tree-paths*. J. Graph Theory 13 (1989), 175-188.
- [ItRo88] Itai, Alon and Rodeh, Michael, *The multi-tree approach to reliability in distributed
  networks*. Inform. and Comput. 79 (1988), 43-59.
- [ChMa88] Cheriyan, Joseph and Maheshwari, S. N., *Finding nonseparating induced cycles and
  independent spanning trees in 3-connected graphs*. J. Algorithms 9 (1988), 507-537.
- [CLY06] Curran, Sean and Lee, Orlando and Yu, Xingxing, *Finding four independent trees*.
  SIAM J. Comput. 35 (2006), 1023-1058.
- [DFKPY25] Draganić, Nemanja and Frankston, Keith and Krivelevich, Michael and Pokrovskiy, Alexey
  and Yepremyan, Liana, *On independent spanning trees in random and pseudorandom graphs*.
  [arXiv:2509.26401](https://arxiv.org/abs/2509.26401)
- [Mo26] Monteiro, Rodrigo Santos, *Independent and end-faithful spanning trees in infinite graphs*.
  [arXiv:2611.28938](https://arxiv.org/abs/2611.28938)
-/

@[expose] public section

open SimpleGraph

namespace IndependentSpanningTrees

variable {V : Type*}

/-- Two spanning trees $T_1, T_2$ on the vertex set $V$ are independent with root $r$ if, for every
vertex $v \neq r$, the paths from $r$ to $v$ in $T_1$ and in $T_2$ are different and have no common
vertices except $r$ and $v$ [Mo26, Definition 1.1].

Some papers only say that the two paths are internally disjoint. The paths have to be different as
well: otherwise the edge $rv$ could be the path from $r$ to $v$ in both trees, and $k$ trees would
not give the $k$ paths of Menger's theorem. -/
def IsIndependent (r : V) (T₁ T₂ : SimpleGraph V) : Prop :=
  ∀ v ≠ r, ∀ (p : T₁.Walk r v) (q : T₂.Walk r v), p.IsPath → q.IsPath →
    p.support ≠ q.support ∧ ∀ w ∈ p.support, w ∈ q.support → w = r ∨ w = v

/-- The graph $G$ has $k$ pairwise independent spanning trees with root $r$. -/
def HasIndependentSpanningTrees (G : SimpleGraph V) (r : V) (k : ℕ) : Prop :=
  ∃ T : Fin k → SimpleGraph V, (∀ i, T i ≤ G ∧ (T i).IsTree) ∧
    Pairwise fun i j => IsIndependent r (T i) (T j)

/--
**The independent spanning trees conjecture** (Zehavi and Itai, 1989 [ZeIt89]).

For every $k$, every finite $k$-connected graph has $k$ pairwise independent spanning trees rooted
at any prescribed vertex.

This is known for $k \leq 4$, see `independent_spanning_trees.variants.le_four`, and open for
$k \geq 5$ [DFKPY25], [Mo26].
-/
@[category research open, AMS 5]
theorem independent_spanning_trees (V : Type) [Fintype V] (G : SimpleGraph V) (k : ℕ)
    (hG : IsKConnected G k) (r : V) : HasIndependentSpanningTrees G r k := by
  sorry

/-- The first open case of the conjecture: every finite $5$-connected graph has five pairwise
independent spanning trees rooted at any prescribed vertex. -/
@[category research open, AMS 5]
theorem independent_spanning_trees.variants.five (V : Type) [Fintype V] (G : SimpleGraph V)
    (hG : IsKConnected G 5) (r : V) : HasIndependentSpanningTrees G r 5 := by
  sorry

/--
The conjecture holds for $k \leq 4$. Itai and Rodeh [ItRo88] proved it for $k = 2$, Cheriyan and
Maheshwari [ChMa88] and, independently, Zehavi and Itai [ZeIt89] for $k = 3$, and Curran, Lee and
Yu [CLY06] for $k = 4$.
-/
@[category research solved, AMS 5]
theorem independent_spanning_trees.variants.le_four (V : Type) [Fintype V] (G : SimpleGraph V)
    (k : ℕ) (hk : k ≤ 4) (hG : IsKConnected G k) (r : V) :
    HasIndependentSpanningTrees G r k := by
  sorry

/-- The conjecture holds for $k = 1$: a connected graph has a spanning tree. -/
@[category test, AMS 5]
theorem independent_spanning_trees.variants.one (V : Type) [Fintype V] (G : SimpleGraph V)
    (hG : IsKConnected G 1) (r : V) : HasIndependentSpanningTrees G r 1 := by
  have hc : G.Connected := by
    have h := hG.2 ∅ (by simp)
    rw [Finset.coe_empty, Set.compl_empty] at h
    exact G.induceUnivIso.connected_iff.mp h
  obtain ⟨T, hT, hT'⟩ := hc.exists_isTree_le
  exact ⟨fun _ => T, fun _ => ⟨hT, hT'⟩, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

/-- The path from $r$ to $v$ in the star with centre $c \neq r$. -/
@[category API, AMS 5]
theorem support_of_isPath_starGraph [DecidableEq V] {c r v : V} (hr : r ≠ c) (hv : v ≠ r)
    (p : (starGraph c).Walk r v) (hp : p.IsPath) :
    p.support = if v = c then [r, v] else [r, c, v] := by
  have hrc : (starGraph c).Adj r c := starGraph_center_adj' hr.symm
  split_ifs with h
  · subst h
    have hq : (Walk.cons hrc .nil).IsPath := by simp [hr]
    rw [((isTree_starGraph v).existsUnique_path r v).unique hp hq]
    simp
  · have hcv : (starGraph c).Adj c v := starGraph_center_adj (Ne.symm h)
    have hq : (Walk.cons hrc (.cons hcv .nil)).IsPath := by
      simp [hr, hv.symm, Ne.symm h]
    rw [((isTree_starGraph c).existsUnique_path r v).unique hp hq]
    simp

/-- The conjecture holds for complete graphs: the stars centred at the vertices other than $r$ are
$|V| - 1$ pairwise independent spanning trees with root $r$. -/
@[category test, AMS 5]
theorem independent_spanning_trees.variants.top (V : Type) [Fintype V] (r : V) :
    HasIndependentSpanningTrees (⊤ : SimpleGraph V) r (Fintype.card V - 1) := by
  classical
  have e : Fin (Fintype.card V - 1) ≃ {a : V // a ≠ r} :=
    (Fintype.equivFinOfCardEq (by simp [Fintype.card_subtype_compl])).symm
  refine ⟨fun i => starGraph (e i : V), fun i => ⟨le_top, isTree_starGraph _⟩, ?_⟩
  intro i j hij v hv p q hp hq
  have hne : (e i : V) ≠ e j := fun h => hij (e.injective (Subtype.ext h))
  rw [support_of_isPath_starGraph (e i).2.symm hv p hp,
    support_of_isPath_starGraph (e j).2.symm hv q hq]
  have := (e i).2
  have := (e j).2
  constructor <;> split_ifs <;> simp_all

/-- The complete graph on two vertices does not have two independent spanning trees. If the two
paths were allowed to be equal, it would have them. -/
@[category test, AMS 5]
theorem not_hasIndependentSpanningTrees_two :
    ¬ HasIndependentSpanningTrees (⊤ : SimpleGraph (Fin 2)) 0 2 := by
  rintro ⟨T, hT, hI⟩
  have hadj (i : Fin 2) : (T i).Adj 0 1 := by
    obtain ⟨w, hw⟩ := (hT i).2.connected.preconnected.exists_adj_of_nontrivial (0 : Fin 2)
    have : w = 1 := by
      have := hw.ne
      omega
    exact this ▸ hw
  refine (hI (by decide : (0 : Fin 2) ≠ 1) 1 (by decide) (.cons (hadj 0) .nil)
    (.cons (hadj 1) .nil) (by simp) (by simp)).1 (by simp)

end IndependentSpanningTrees
