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

public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Paths
public import Mathlib.Data.Fintype.List
public import Mathlib.Order.Lattice.Nat

@[expose] public section

/-!
# Path number of a simple graph

This file defines the path number (detour order) `SimpleGraph.pathNumber` of a simple graph,
together with basic bounds and monotonicity properties for finite graphs.
-/

namespace SimpleGraph

variable {V : Type*}

/-- The *path number* $\operatorname{pn}(G)$ (also called the *detour order*) of a graph: the
largest number of vertices in a path of $G$.

This definition is intended for finite graphs (where the set of path vertex-counts is bounded
above by `Fintype.card V`). For an empty graph, or an infinite graph with paths of unbounded
length, the natural-number `sSup` takes the junk value `0`. -/
noncomputable def pathNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n}

/-- The number of vertices of a path in a graph on a finite vertex set is bounded by the number
of vertices. -/
theorem support_length_le_card [Fintype V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.support.length ≤ Fintype.card V :=
  hp.support_nodup.length_le_card

/-- The set of numbers of vertices of paths of $G$ is bounded above when `V` is finite. -/
theorem bddAbove_pathLengths [Fintype V] (G : SimpleGraph V) :
    BddAbove {n | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n} :=
  ⟨Fintype.card V, by rintro n ⟨u, v, p, hp, rfl⟩; exact support_length_le_card hp⟩

/-- Every path of a finite graph $G$ has at most $\operatorname{pn}(G)$ vertices. -/
theorem support_length_le_pathNumber [Fintype V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.support.length ≤ G.pathNumber :=
  le_csSup (bddAbove_pathLengths G) ⟨u, v, p, hp, rfl⟩

/-- If every path of $G$ has at most $k$ vertices, then $\operatorname{pn}(G) \le k$. -/
theorem pathNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.support.length ≤ k) : G.pathNumber ≤ k :=
  csSup_le' (by rintro n ⟨u, v, p, hp, rfl⟩; exact h u v p hp)

/-- The path number of a nonempty finite graph is positive, since every vertex is a path with
one vertex. -/
theorem pathNumber_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ G.pathNumber := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using support_length_le_pathNumber (G := G) (Walk.IsPath.nil (u := v))

/-- The path number of a finite graph is at most its number of vertices. -/
theorem pathNumber_le_card [Fintype V] (G : SimpleGraph V) : G.pathNumber ≤ Fintype.card V :=
  pathNumber_le fun _ _ _ hp => support_length_le_card hp

/-- The path number of an induced subgraph is at most the path number of the graph. -/
theorem pathNumber_induce_le [Fintype V] (G : SimpleGraph V) (A : Set V) :
    (G.induce A).pathNumber ≤ G.pathNumber := by
  apply pathNumber_le
  intro u v p hp
  have h := support_length_le_pathNumber
    (hp.map (f := (SimpleGraph.Embedding.induce (G := G) A).toHom)
      (SimpleGraph.Embedding.induce (G := G) A).injective)
  rwa [Walk.support_map, List.length_map] at h

/-- If every path of $G$ whose vertices all lie in $A$ has at most $k$ vertices, then the
subgraph induced by $A$ has path number at most $k$. -/
theorem pathNumber_induce_le_of_forall [Fintype V] (G : SimpleGraph V) (A : Set V) {k : ℕ}
    (h : ∀ (u v : V) (p : G.Walk u v), p.IsPath → (∀ x ∈ p.support, x ∈ A) →
      p.support.length ≤ k) :
    (G.induce A).pathNumber ≤ k := by
  apply pathNumber_le
  intro u v p hp
  let f : G.induce A ↪g G := SimpleGraph.Embedding.induce (G := G) A
  have h' := h (f u) (f v) (p.map f.toHom) (hp.map f.injective) (by
    intro x hx
    rw [Walk.support_map] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.2)
  rwa [Walk.support_map, List.length_map] at h'

/-- The induced subgraph on all vertices has the same path number as the graph. -/
theorem pathNumber_induce_univ [Fintype V] (G : SimpleGraph V) :
    (G.induce (Set.univ : Set V)).pathNumber = G.pathNumber := by
  let e : G.induce (Set.univ : Set V) ≃g G := SimpleGraph.induceUnivIso G
  apply le_antisymm (pathNumber_induce_le G _)
  apply pathNumber_le
  intro x y q hq
  have h2 := support_length_le_pathNumber (G := G.induce (Set.univ : Set V))
    (hq.map (f := e.symm.toHom) e.symm.injective)
  rwa [Walk.support_map, List.length_map] at h2

/-! ### Sanity checks -/

/-- The complete graph $K_3$ has path number $3$. -/
theorem pathNumber_completeGraph_fin_three : (⊤ : SimpleGraph (Fin 3)).pathNumber = 3 := by
  apply le_antisymm
  · simpa using pathNumber_le_card (⊤ : SimpleGraph (Fin 3))
  · let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 :=
      Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
        (Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide) Walk.nil)
    have hp : p.IsPath := by rw [Walk.isPath_def]; decide
    have := support_length_le_pathNumber hp
    simpa [p] using this

/-- The graph with no edges on three vertices has path number $1$. -/
theorem pathNumber_bot_fin_three : (⊥ : SimpleGraph (Fin 3)).pathNumber = 1 := by
  apply le_antisymm
  · apply pathNumber_le
    intro u v p hp
    cases p with
    | nil => simp
    | cons h _ => exact absurd h (by simp)
  · exact pathNumber_pos _

end SimpleGraph
