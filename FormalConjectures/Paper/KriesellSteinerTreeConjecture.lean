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

/-- The set of edges of `G` crossing the cut `(A, Aᶜ)`. -/
def cutEdges (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e ∈ G.edgeSet | ∃ u ∈ A, ∃ v ∉ A, e = s(u, v)}

/-- A terminal set `S ⊆ V` is `m`-edge-connected in `G` if every cut separating two vertices
of `S` contains at least `m` edges of `G`. -/
def IsEdgeConnectedSet (G : SimpleGraph V) (S : Set V) (m : ℕ) : Prop :=
  ∀ A : Set V, (S ∩ A).Nonempty → (S \ A).Nonempty → m ≤ (cutEdges G A).ncard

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
  fun A hA₁ hA₂ => hle.trans (h A hA₁ hA₂)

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
    {u v : V} (hu : u ∈ S) (hv : v ∈ S) : G.Reachable u v := by
  by_contra hnr
  let A : Set V := {w | G.Reachable u w}
  have hA₁ : (S ∩ A).Nonempty := ⟨u, hu, SimpleGraph.Reachable.refl u⟩
  have hA₂ : (S \ A).Nonempty := ⟨v, hv, hnr⟩
  have hcard : 1 ≤ (cutEdges G A).ncard := h A hA₁ hA₂
  have hne : (cutEdges G A).Nonempty := by
    by_contra hempty
    rw [Set.not_nonempty_iff_eq_empty] at hempty
    simp [hempty] at hcard
  obtain ⟨e, he_edge, x, hxA, y, hyA, rfl⟩ := hne
  have hadj : G.Adj x y := he_edge
  exact hyA (hxA.trans hadj.reachable)

/-- Concrete sanity check: in `K₃`, the path `0 - 1 - 2` is a spanning `V`-Steiner tree,
verifying `HasSteinerTreePacking (⊤ : SimpleGraph (Fin 3)) Set.univ 1`. -/
@[category test, AMS 5]
theorem kriesell_steiner_tree_conjecture.variants.complete_three :
    HasSteinerTreePacking (⊤ : SimpleGraph (Fin 3)) Set.univ 1 := by
  let P : (⊤ : SimpleGraph (Fin 3)).Subgraph :=
    { verts := Set.univ
      Adj := fun x y => (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) ∨ (x = 1 ∧ y = 2) ∨ (x = 2 ∧ y = 1)
      adj_sub := by
        intro x y h
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide
      edge_vert := fun _ => Set.mem_univ _
      symm := ⟨fun x y h => by
        rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp⟩ }
  have htree : IsSteinerTree (⊤ : SimpleGraph (Fin 3)) Set.univ P := by
    refine ⟨Set.Subset.rfl, ?_, ?_⟩
    · refine ⟨fun a b => ?_⟩
      have h01 : P.coe.Adj ⟨0, trivial⟩ ⟨1, trivial⟩ := Or.inl ⟨rfl, rfl⟩
      have h12 : P.coe.Adj ⟨1, trivial⟩ ⟨2, trivial⟩ := Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
      have h0_all : ∀ x : P.verts, P.coe.Reachable ⟨0, trivial⟩ x := by
        intro ⟨x, _⟩
        fin_cases x
        · exact SimpleGraph.Reachable.refl _
        · exact h01.reachable
        · exact h01.reachable.trans h12.reachable
      exact (h0_all a).symm.trans (h0_all b)
    · intro a c hc
      have h3 : 3 ≤ c.length := hc.three_le_length
      cases c with
      | nil => simp at h3
      | cons h1 w1 =>
        cases w1 with
        | nil => simp at h3
        | cons h2 w2 =>
          cases w2 with
          | nil => simp at h3
          | cons h3' w3 =>
            rename_i v1 v2 v3
            have hne12 : a ≠ v2 := by
              intro heq
              have hnd := hc.edges_nodup
              subst heq
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.1 (Or.inl Sym2.eq_swap)
            have hne23 : v1 ≠ v3 := by
              intro heq
              have hnd := hc.edges_nodup
              subst heq
              simp only [SimpleGraph.Walk.edges_cons, List.nodup_cons, List.mem_cons] at hnd
              exact hnd.2.1 (Or.inl Sym2.eq_swap)
            rcases a with ⟨u, _⟩
            rcases v1 with ⟨v1, _⟩
            rcases v2 with ⟨v2, _⟩
            rcases v3 with ⟨v3, _⟩
            have hne12' : u ≠ v2 := fun h => hne12 (Subtype.ext h)
            have hne23' : v1 ≠ v3 := fun h => hne23 (Subtype.ext h)
            change (u = 0 ∧ v1 = 1) ∨ (u = 1 ∧ v1 = 0) ∨ (u = 1 ∧ v1 = 2) ∨ (u = 2 ∧ v1 = 1) at h1
            change (v1 = 0 ∧ v2 = 1) ∨ (v1 = 1 ∧ v2 = 0) ∨ (v1 = 1 ∧ v2 = 2) ∨ (v1 = 2 ∧ v2 = 1) at h2
            change (v2 = 0 ∧ v3 = 1) ∨ (v2 = 1 ∧ v3 = 0) ∨ (v2 = 1 ∧ v3 = 2) ∨ (v2 = 2 ∧ v3 = 1) at h3'
            rcases h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
              rcases h2 with ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ | ⟨h2a, rfl⟩ <;>
              first
              | exact absurd h2a (by decide)
              | exact absurd rfl hne12'
              | (rcases h3' with ⟨h3a, rfl⟩ | ⟨h3a, rfl⟩ | ⟨h3a, rfl⟩ | ⟨h3a, rfl⟩ <;>
                  first
                  | exact absurd h3a (by decide)
                  | exact absurd rfl hne23')
  exact ⟨fun _ => P, fun _ => htree, fun i j hij => absurd (Subsingleton.elim i j) hij⟩

end KriesellSteinerTreeConjecture
