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

/-- An $(a, b)$-partition of $G$: a set $A$ of vertices such that the subgraph induced by $A$
has path number at most $a$ and the subgraph induced by the complement of $A$ has path number
at most $b$. -/
@[category API, AMS 5]
def HasPathPartition (G : SimpleGraph V) (a b : ℕ) : Prop :=
  ∃ A : Set V, (G.induce A).pathNumber ≤ a ∧ (G.induce Aᶜ).pathNumber ≤ b

/--
**The Path Partition Conjecture (Lovász–Mihók, 1981).** For every finite graph $G$ and all
positive integers $a$ and $b$ with $\operatorname{pn}(G) \le a + b$, the graph $G$ has an
$(a, b)$-partition.
-/
@[category research open, AMS 5]
theorem path_partition_conjecture [Fintype V] (G : SimpleGraph V) (a b : ℕ)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (h : G.pathNumber ≤ a + b) : HasPathPartition G a b := by
  sorry

/-! ### Sanity checks -/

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

/-- Every finite graph has an $(a, \operatorname{pn}(G))$-partition, by taking the first part
empty: a trivial instance of the conjecture. -/
@[category test, AMS 5]
theorem hasPathPartition_zero_right [Fintype V] (G : SimpleGraph V) (a : ℕ) :
    HasPathPartition G a G.pathNumber := by
  refine ⟨∅, ?_, ?_⟩
  · have : IsEmpty (↥(∅ : Set V)) := ⟨fun x => x.2⟩
    simp [pathNumber, IsEmpty.exists_iff]
  · rw [Set.compl_empty, pathNumber_induce_univ]

end PathPartitionConjecture
