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
# A clustered form of the odd Hadwiger conjecture

*References:*
- [arXiv:2612.31855](https://arxiv.org/abs/2612.31855)
  **Hadwiger's Conjecture and Chordal Partitions**
  by *David R. Wood*, Conjecture F.

An odd $H$-model in $G$ consists of pairwise vertex-disjoint trees $(T_x)_{x \in V(H)}$ whose
vertices are labelled $0$ and $1$, so that the ends of each tree edge have different labels, and
such that for each edge $xy$ of $H$ some edge of $G$ joining $T_x$ and $T_y$ has equally labelled
ends. The odd Hadwiger number $h_o(G)$ is the largest $t$ such that $G$ has an odd $K_t$-model.

The Odd Hadwiger Conjecture of Gerards and Seymour, that $\chi(G) \leq h_o(G)$, has been
disproved. Wood proves that every graph has a $2 h_o(G)$-colouring with clustering at most $2$,
where an improper colouring has clustering at most $c$ if every monochromatic component has at
most $c$ vertices, and conjectures that $h_o(G)$ colours suffice. The paper proves this for
graphs of independence number at most $2$.
-/

@[expose] public section

open SimpleGraph

namespace Arxiv.«2612.31855»

/-- An **odd $H$-model** in $G$: pairwise vertex-disjoint trees `T x`, one for each vertex of
`H`, and a labelling `lab` of the vertices of `G` by `0` and `1` such that the two ends of every
edge inside a tree get different labels, and for every edge `x y` of `H` there is an edge of `G`
between the trees `T x` and `T y` whose ends get the same label. -/
def IsOddModel {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) (T : W → G.Subgraph)
    (lab : V → Fin 2) : Prop :=
  (∀ x, (T x).coe.IsTree) ∧
  (∀ x y, x ≠ y → Disjoint (T x).verts (T y).verts) ∧
  (∀ x, ∀ u ∈ (T x).verts, ∀ v ∈ (T x).verts, (T x).Adj u v → lab u ≠ lab v) ∧
  (∀ x y, H.Adj x y → ∃ u ∈ (T x).verts, ∃ v ∈ (T y).verts, G.Adj u v ∧ lab u = lab v)

/-- `G` contains `H` as an **odd minor**. -/
def IsOddMinor {W V : Type*} (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (T : W → G.Subgraph) (lab : V → Fin 2), IsOddModel H G T lab

/-- The **odd Hadwiger number** $h_o(G)$: the largest $t \leq |V|$ such that $G$ contains $K_t$
as an odd minor. -/
noncomputable def oddHadwigerNumber {V : Type*} [Fintype V] (G : SimpleGraph V) : ℕ := by
  classical
  exact Nat.findGreatest (fun t => IsOddMinor (⊤ : SimpleGraph (Fin t)) G) (Fintype.card V)

/-- The (not necessarily proper) colouring `col` of `G` with colours in `Fin k` has
**clustering at most** `c` if every monochromatic component has at most `c` vertices. -/
def HasClusteringAtMost {V : Type*} (G : SimpleGraph V) {k : ℕ} (col : V → Fin k)
    (c : ℕ) : Prop :=
  ∀ i : Fin k, ∀ K : (G.induce {v | col v = i}).ConnectedComponent, K.supp.ncard ≤ c

/--
**Conjecture F (Wood, 2026).** Every graph $G$ has an $h_o(G)$-colouring with clustering at
most $2$.
-/
@[category research open, AMS 5]
theorem odd_hadwiger_clustering :
    ∀ (V : Type) [Fintype V] (G : SimpleGraph V),
      ∃ col : V → Fin (oddHadwigerNumber G), HasClusteringAtMost G col 2 := by
  sorry

end Arxiv.«2612.31855»
