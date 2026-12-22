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
# The Path Partition Conjecture

*References:*
- J. M. Laborde, C. Payan and N. H. Xuong, *Independent sets and longest directed paths in
  digraphs*, in *Graphs and other combinatorial topics* (Prague, 1982), Teubner-Texte Math. 59,
  1983, 173–177.
- M. Frick, *A survey of the path partition conjecture*, Discuss. Math. Graph Theory 33 (2013),
  117–131.
- J. Hodor and M. Milanič, *Longest paths in graphs can be split in half*,
  [arXiv:2612.24047](https://arxiv.org/abs/2612.24047) (2026).

The *path number* $\operatorname{pn}(G)$ of a finite graph $G$ (also called its *detour order*)
is the largest number of vertices in a path of $G$. For positive integers $a$ and $b$, an
$(a, b)$-partition of $G$ is a partition of $V(G)$ into two (possibly empty) sets $A$ and $B$
such that $\operatorname{pn}(G[A]) \le a$ and $\operatorname{pn}(G[B]) \le b$.

The Path Partition Conjecture, formulated by Lovász and Mihók in 1981 and first published by
Laborde, Payan and Xuong, asserts that whenever $\operatorname{pn}(G) \le a + b$, the graph $G$
has an $(a, b)$-partition. It is known when $\min(a, b) \le 9$, and for several graph classes
(for instance weakly pancyclic graphs, claw-free graphs and $P_5$-free graphs). In December 2026
Hodor and Milanič proved the balanced case: every graph with path number $q$ has an
$(a, b)$-partition whenever $a \le b \le a + 2$ and $a + b \ge q$; in particular it has a vertex
partition into two sets each inducing a subgraph of path number at most $\lceil q/2 \rceil$.
The general conjecture remains open.
-/

@[expose] public section

namespace PathPartitionConjecture

open SimpleGraph

variable {V : Type*}

/-- The *path number* $\operatorname{pn}(G)$ of a graph: the largest number of vertices in a
path of $G$. (The empty graph has path number $0$.) -/
@[category API, AMS 5]
noncomputable def pathNumber (G : SimpleGraph V) : ℕ :=
  sSup {n | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n}

/-- An $(a, b)$-partition of $G$: a set $A$ of vertices such that the subgraph induced by $A$
has path number at most $a$ and the subgraph induced by the complement of $A$ has path number
at most $b$. -/
@[category API, AMS 5]
def HasPathPartition (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ A : Set V, pathNumber (G.induce A) ≤ a ∧ pathNumber (G.induce Aᶜ) ≤ b

/--
**The Path Partition Conjecture (Lovász–Mihók, 1981).** For every finite graph $G$ and all
positive integers $a$ and $b$ with $\operatorname{pn}(G) \le a + b$, the graph $G$ has an
$(a, b)$-partition.
-/
@[category research open, AMS 5]
theorem path_partition_conjecture [Fintype V] (G : SimpleGraph V) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : pathNumber G ≤ a + b) : HasPathPartition G a b := by
  sorry

/-! ### Basic properties of the path number -/


/-- The number of vertices of a path in a graph on a finite vertex set is bounded by the number
of vertices. -/
@[category API, AMS 5]
theorem support_length_le_card [Fintype V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v} (hp : p.IsPath) :
    p.support.length ≤ Fintype.card V := by
  exact hp.support_nodup.length_le_card

/-- The set of numbers of vertices of paths of $G$ is bounded above. -/
@[category API, AMS 5]
theorem bddAbove_pathLengths [Fintype V] (G : SimpleGraph V) :
    BddAbove {n | ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.support.length = n} :=
  ⟨Fintype.card V, by rintro n ⟨u, v, p, hp, rfl⟩; exact support_length_le_card hp⟩

/-- Every path of $G$ has at most $\operatorname{pn}(G)$ vertices. -/
@[category API, AMS 5]
theorem support_length_le_pathNumber [Fintype V] {G : SimpleGraph V} {u v : V} {p : G.Walk u v}
    (hp : p.IsPath) : p.support.length ≤ pathNumber G :=
  le_csSup (bddAbove_pathLengths G) ⟨u, v, p, hp, rfl⟩

/-- If every path of $G$ has at most $k$ vertices, then $\operatorname{pn}(G) \le k$. -/
@[category API, AMS 5]
theorem pathNumber_le {G : SimpleGraph V} {k : ℕ}
    (h : ∀ (u v : V) (p : G.Walk u v), p.IsPath → p.support.length ≤ k) : pathNumber G ≤ k :=
  csSup_le' (by rintro n ⟨u, v, p, hp, rfl⟩; exact h u v p hp)

/-- The path number of a nonempty finite graph is positive, since every vertex is a path with
one vertex. -/
@[category API, AMS 5]
theorem pathNumber_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) : 1 ≤ pathNumber G := by
  obtain ⟨v⟩ := ‹Nonempty V›
  simpa using support_length_le_pathNumber (G := G) (Walk.IsPath.nil (u := v))

/-- The path number of a finite graph is at most its number of vertices. -/
@[category API, AMS 5]
theorem pathNumber_le_card [Fintype V] (G : SimpleGraph V) : pathNumber G ≤ Fintype.card V :=
  pathNumber_le fun _ _ _ hp => support_length_le_card hp

/-- The path number of an induced subgraph is at most the path number of the graph. -/
@[category API, AMS 5]
theorem pathNumber_induce_le [Fintype V] (G : SimpleGraph V) (A : Set V) :
    pathNumber (G.induce A) ≤ pathNumber G := by
  apply pathNumber_le
  intro u v p hp
  have h := support_length_le_pathNumber
    (hp.map (f := (SimpleGraph.Embedding.induce (G := G) A).toHom)
      (SimpleGraph.Embedding.induce (G := G) A).injective)
  rwa [Walk.support_map, List.length_map] at h

/-- If every path of $G$ whose vertices all lie in $A$ has at most $k$ vertices, then the
subgraph induced by $A$ has path number at most $k$. -/
@[category API, AMS 5]
theorem pathNumber_induce_le_of_forall [Fintype V] (G : SimpleGraph V) (A : Set V) {k : ℕ}
    (h : ∀ (u v : V) (p : G.Walk u v), p.IsPath → (∀ x ∈ p.support, x ∈ A) →
      p.support.length ≤ k) :
    pathNumber (G.induce A) ≤ k := by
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
@[category API, AMS 5]
theorem pathNumber_induce_univ [Fintype V] (G : SimpleGraph V) :
    pathNumber (G.induce (Set.univ : Set V)) = pathNumber G := by
  let e : G.induce (Set.univ : Set V) ≃g G := SimpleGraph.induceUnivIso G
  apply le_antisymm (pathNumber_induce_le G _)
  apply pathNumber_le
  intro x y q hq
  have h2 := support_length_le_pathNumber (G := G.induce (Set.univ : Set V))
    (hq.map (f := e.symm.toHom) e.symm.injective)
  rwa [Walk.support_map, List.length_map] at h2

/-! ### Sanity checks -/

/-- The complete graph $K_3$ has path number $3$. -/
@[category test, AMS 5]
theorem pathNumber_completeGraph_fin_three : pathNumber (⊤ : SimpleGraph (Fin 3)) = 3 := by
  apply le_antisymm
  · simpa using pathNumber_le_card (⊤ : SimpleGraph (Fin 3))
  · let p : (⊤ : SimpleGraph (Fin 3)).Walk 0 2 :=
      Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 0 1 by decide)
        (Walk.cons (show (⊤ : SimpleGraph (Fin 3)).Adj 1 2 by decide) Walk.nil)
    have hp : p.IsPath := by rw [Walk.isPath_def]; decide
    have := support_length_le_pathNumber hp
    simpa [p] using this

/-- $K_3$ has a $(1, 2)$-partition: a single vertex and an edge. -/
@[category test, AMS 5]
theorem hasPathPartition_completeGraph_fin_three :
    HasPathPartition (⊤ : SimpleGraph (Fin 3)) 1 2 := by
  refine ⟨{0}, ?_, ?_⟩
  · apply pathNumber_induce_le_of_forall
    intro u v p hp hA
    have hsub : p.support.toFinset ⊆ {0} := by
      intro x hx
      simpa using hA x (List.mem_toFinset.mp hx)
    calc p.support.length = p.support.toFinset.card :=
          (List.toFinset_card_of_nodup hp.support_nodup).symm
      _ ≤ ({0} : Finset (Fin 3)).card := Finset.card_le_card hsub
      _ = 1 := rfl
  · apply pathNumber_induce_le_of_forall
    intro u v p hp hA
    have hsub : p.support.toFinset ⊆ {1, 2} := by
      intro x hx
      have := hA x (List.mem_toFinset.mp hx)
      fin_cases x <;> simp_all
    calc p.support.length = p.support.toFinset.card :=
          (List.toFinset_card_of_nodup hp.support_nodup).symm
      _ ≤ ({1, 2} : Finset (Fin 3)).card := Finset.card_le_card hsub
      _ = 2 := by decide

/-- The graph with no edges on three vertices has path number $1$. -/
@[category test, AMS 5]
theorem pathNumber_bot_fin_three : pathNumber (⊥ : SimpleGraph (Fin 3)) = 1 := by
  apply le_antisymm
  · apply pathNumber_le
    intro u v p hp
    cases p with
    | nil => simp
    | cons h _ => exact absurd h (by simp)
  · exact pathNumber_pos _

/-- Every finite graph has an $(a, \operatorname{pn}(G))$-partition, by taking the first part
empty: a trivial instance of the conjecture. -/
@[category test, AMS 5]
theorem hasPathPartition_zero_right [Fintype V] (G : SimpleGraph V) (a : ℕ) :
    HasPathPartition G a (pathNumber G) := by
  refine ⟨∅, ?_, ?_⟩
  · have : IsEmpty (↥(∅ : Set V)) := ⟨fun x => x.2⟩
    simp [pathNumber, IsEmpty.exists_iff]
  · rw [Set.compl_empty, pathNumber_induce_univ]

end PathPartitionConjecture
