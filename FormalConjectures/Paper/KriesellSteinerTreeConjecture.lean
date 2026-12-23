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
# Kriesell's conjecture on packing Steiner trees (2003)

Let $G$ be a finite graph and $S \subseteq V(G)$ a nonempty set of *terminals*. An *$S$-Steiner
tree* of $G$ is a subtree of $G$ whose vertex set contains $S$. The set $S$ is *$m$-edge-connected
in $G$* if every edge cut separating two vertices of $S$ contains at least $m$ edges of $G$.

Kriesell conjectured in 2003 that if $S$ is $2k$-edge-connected in $G$, then $G$ contains $k$
pairwise edge-disjoint $S$-Steiner trees, generalizing the Nash-Williams–Tutte spanning-tree
packing theorem (the case $S = V(G)$). Note that while Kriesell originally stated the conjecture
for finite multigraphs, subdividing every edge once shows that the restriction to finite simple
graphs is logically equivalent.

The best known general linear bounds are $24k$ (Lau 2007), $6.5k$ (West–Wu 2012), and $5k + 4$
(DeVos–McDonald–Pivotto 2016); the exact $2k$ bound remains open.

*References:*
* [Kr03] Kriesell, M. (2003). "Edge-disjoint trees containing some given vertices in a graph."
  *J. Combin. Theory Ser. B* 88(1), pp. 53--65.
* [La07] Lau, L. C. (2007). "An approximate max-Steiner-tree-packing min-Steiner-cut theorem."
  *Combinatorica* 27, pp. 71--90.
* [WW12] West, D. B. and Wu, H. (2012). "Packing of Steiner trees and $S$-connectors in graphs."
  *J. Combin. Theory Ser. B* 102(1), pp. 186--205.
* [DMP16] DeVos, M., McDonald, J. and Pivotto, I. (2016). "Packing Steiner trees."
  *J. Combin. Theory Ser. B* 119, pp. 178--213.
* [AM26] Aurichi, L., Magalhães Júnior, P. and Monteiro, R. S. (2026). "Kriesell's conjecture for
  infinite graphs." [arXiv:2609.11534](https://arxiv.org/abs/2609.11534)
-/

@[expose] public section

open SimpleGraph

namespace KriesellSteinerTreeConjecture

variable {V : Type*}

/-- A terminal set `S ⊆ V` is `m`-edge-connected in `G` if any two terminals of `S` remain in the
same connected component after deleting fewer than `m` edges of `G`. Equivalently, every cut
separating two vertices of `S` contains at least `m` edges of `G`. -/
def IsEdgeConnectedSet (G : SimpleGraph V) (S : Set V) (m : ℕ) : Prop :=
  ∀ u ∈ S, ∀ v ∈ S, G.IsEdgeReachable m u v

/-- A subgraph `T` of `G` is an `S`-Steiner tree if `T` is a tree whose vertex set contains
all terminals in `S`. -/
def IsSteinerTree (G : SimpleGraph V) (S : Set V) (T : G.Subgraph) : Prop :=
  S ⊆ T.verts ∧ T.coe.IsTree

/-- `G` admits a packing of `k` pairwise edge-disjoint `S`-Steiner trees. -/
def HasSteinerTreePacking (G : SimpleGraph V) (S : Set V) (k : ℕ) : Prop :=
  ∃ T : Fin k → G.Subgraph,
    (∀ i, IsSteinerTree G S (T i)) ∧
    Pairwise (fun i j => Disjoint (T i).edgeSet (T j).edgeSet)

/--
**Kriesell's Steiner tree packing conjecture (2003).**

If $G$ is a finite simple graph and $S \subseteq V(G)$ is a nonempty $2k$-edge-connected subset
of vertices in $G$, then $G$ contains $k$ pairwise edge-disjoint $S$-Steiner trees.
-/
@[category research open, AMS 5]
theorem kriesell_steiner_tree_conjecture :
    ∀ {V : Type} [Finite V] (G : SimpleGraph V) (S : Set V) (k : ℕ),
      S.Nonempty → IsEdgeConnectedSet G S (2 * k) → HasSteinerTreePacking G S k := by
  sorry

/-- Edge-connectivity of a terminal set is downward monotone in the connectivity parameter. -/
@[category API, AMS 5]
theorem isEdgeConnectedSet_mono {G : SimpleGraph V} {S : Set V} {m m' : ℕ}
    (h : IsEdgeConnectedSet G S m) (hle : m' ≤ m) : IsEdgeConnectedSet G S m' :=
  fun u hu v hv => (h u hu v hv).anti (by exact_mod_cast hle)

/-- Every graph trivially admits a packing of `0` Steiner trees. -/
@[category test, AMS 5]
theorem kriesell_steiner_tree_conjecture.variants.zero (G : SimpleGraph V) (S : Set V) :
    HasSteinerTreePacking G S 0 :=
  ⟨Fin.elim0, fun i => i.elim0, fun i => i.elim0⟩

/-- For a singleton terminal set `{v}`, the one-vertex edgeless subgraph on `{v}` can be
repeated `k` times to give `k` pairwise edge-disjoint `{v}`-Steiner trees. -/
@[category test, AMS 5]
theorem kriesell_steiner_tree_conjecture.variants.singleton (G : SimpleGraph V) (v : V) (k : ℕ) :
    HasSteinerTreePacking G {v} k := by
  let T₀ : G.Subgraph :=
    { verts := {v}
      Adj := fun _ _ => False
      adj_sub := fun h => False.elim h
      edge_vert := fun h => False.elim h
      symm := ⟨fun _ _ h => False.elim h⟩ }
  have htree : IsSteinerTree G {v} T₀ := by
    refine ⟨Set.Subset.rfl, ?_, ?_⟩
    · refine ⟨fun a b => ?_⟩
      have ha : a.1 = v := a.2
      have hb : b.1 = v := b.2
      have hab : a = b := Subtype.ext (ha.trans hb.symm)
      rw [hab]
    · intro a c hc
      cases c with
      | nil => exact hc.ne_nil rfl
      | cons h _ => exact False.elim h
  have hedge : T₀.edgeSet = ∅ := by
    ext e
    refine ⟨fun he => ?_, fun h => False.elim h⟩
    induction e using Sym2.ind with
    | _ x y => exact False.elim he
  refine ⟨fun _ => T₀, fun _ => htree, fun _ _ _ => ?_⟩
  simp [hedge]

/-- If `S` is `1`-edge-connected in `G`, then any two terminals in `S` lie in the same
connected component of `G`. -/
@[category test, AMS 5]
theorem kriesell_steiner_tree_conjecture.variants.reachable_of_one_edge_connected
    {G : SimpleGraph V} {S : Set V} (h : IsEdgeConnectedSet G S 1)
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : G.Reachable u v :=
  isEdgeReachable_one.mp (h u hu v hv)

end KriesellSteinerTreeConjecture
