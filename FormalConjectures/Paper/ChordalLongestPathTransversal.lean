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
# The chordal longest-path transversal question

*References:*
* [BGLS04] P. Balister, E. Győri, J. Lehel and R. Schelp, *Longest paths in circular-arc
  graphs*, Combin. Probab. Comput. 13 (2004), 311–317.
* [We] D. B. West, *Open Problems – Graph Theory and Combinatorics*,
  [Hitting all longest paths](https://dwest.web.illinois.edu/openp/pathtran.html).
* [HP20] D. J. Harvey and M. S. Payne, *Intersecting longest paths in chordal graphs*,
  [arXiv:2012.07221](https://arxiv.org/abs/2012.07221).
* [LMW24] J. A. Long Jr, K. G. Milans and M. C. Wigal, *Longest path and cycle transversals
  in chordal graphs*, [arXiv:2412.20729](https://arxiv.org/abs/2412.20729), 24 August 2026.

Gallai asked whether every finite connected graph has a vertex that lies on every
longest path. That statement is false in general. Balister, Győri, Lehel and
Schelp asked the same question for chordal graphs. Interval graphs, split graphs
and trees are known to have such a vertex. Long, Milans and Wigal prove that a
connected chordal graph on $n$ vertices has a longest-path transversal of size
$O(\log^2 n)$, and record that the existence of a single common vertex remains
open.
-/

@[expose] public section

open SimpleGraph

namespace ChordalLongestPathTransversal

variable {V : Type*}

/-- A walk `p` is a **longest path** when it is a path and no path of `G` is longer. -/
def IsLongestPath (G : SimpleGraph V) {u v : V} (p : G.Walk u v) : Prop :=
  p.IsPath ∧ ∀ (u' v' : V) (q : G.Walk u' v'), q.IsPath → q.length ≤ p.length

/-- `v` **lies on every longest path** of `G` when every longest path contains `v`. -/
def LiesOnEveryLongestPath (G : SimpleGraph V) (v : V) : Prop :=
  ∀ (u w : V) (p : G.Walk u w), IsLongestPath G p → v ∈ p.support

/--
**The chordal longest-path transversal question.**

Does every finite connected chordal graph have a vertex that lies on every
longest path?
-/
@[category research open, question, AMS 5]
theorem chordal_longest_path_transversal :
    ∀ {V : Type} [Fintype V] (G : SimpleGraph V),
      G.Connected → G.IsChordal → ∃ v : V, LiesOnEveryLongestPath G v := by
  sorry

/-- An acyclic graph is chordal. -/
@[category API, AMS 5]
lemma isChordal_of_isAcyclic {G : SimpleGraph V} (h : G.IsAcyclic) : G.IsChordal := by
  intro k hk ⟨f⟩
  have hfree : (cycleGraph k).Free G := (isAcyclic_iff_free_cycleGraph.mp h) k (by omega)
  exact hfree f.isContained

/-- Every path graph is chordal. -/
@[category API, AMS 5]
lemma isChordal_pathGraph (n : ℕ) : (pathGraph n).IsChordal :=
  isChordal_of_isAcyclic (isAcyclic_pathGraph n)

/-- Every complete graph is chordal. -/
@[category API, AMS 5]
lemma isChordal_completeGraph : (⊤ : SimpleGraph V).IsChordal := by
  intro k hk ⟨f⟩
  have htop : cycleGraph k = ⊤ := by
    ext u v
    constructor
    · intro huv
      exact (cycleGraph k).ne_of_adj huv
    · intro huv
      exact f.map_adj_iff.mp (f.injective.ne huv)
  exact (not_le_of_gt hk) (cycleGraph_eq_top_iff.mp htop)

/-- The $4$-cycle is not chordal. -/
@[category API, AMS 5]
lemma not_isChordal_cycleGraph_four : ¬ (cycleGraph 4).IsChordal := by
  intro h
  exact h 4 (by decide) IsIndContained.rfl

/-- A path visits at most every vertex. -/
@[category API, AMS 5]
lemma length_add_one_le_card [Fintype V] {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) : p.length + 1 ≤ Fintype.card V := by
  simpa [Walk.length_support] using hp.support_nodup.length_le_card

/-- If a path visits every vertex, then every vertex lies on it. -/
@[category API, AMS 5]
lemma mem_support_of_length_add_one_eq_card [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} {u v : V}
    (p : G.Walk u v) (hp : p.IsPath) (hlen : p.length + 1 = Fintype.card V) (w : V) :
    w ∈ p.support := by
  have hcard : p.support.toFinset.card = Fintype.card V := by
    rw [List.toFinset_card_of_nodup hp.support_nodup, Walk.length_support, hlen]
  have hsupp : p.support.toFinset = Finset.univ :=
    Finset.eq_univ_of_card _ hcard
  exact List.mem_toFinset.mp (hsupp ▸ Finset.mem_univ w)

/-- Consecutive vertices of `finRange n` are adjacent in the path graph. -/
@[category API, AMS 5]
lemma isChain_finRange_pathGraph (n : ℕ) :
    (List.finRange n).IsChain (pathGraph n).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp [pathGraph_adj, List.getElem_finRange]

/-- Consecutive vertices of `finRange n` are adjacent in the complete graph. -/
@[category API, AMS 5]
lemma isChain_finRange_top (n : ℕ) :
    (List.finRange n).IsChain (⊤ : SimpleGraph (Fin n)).Adj := by
  rw [List.isChain_iff_getElem]
  intro i hi
  simp [List.getElem_finRange]

/-- The path graph on `n+1` vertices has a path through every vertex. -/
@[category API, AMS 5]
lemma exists_spanning_path_pathGraph (n : ℕ) :
    ∃ (u v : Fin (n + 1)) (p : (pathGraph (n + 1)).Walk u v),
      p.IsPath ∧ p.length + 1 = n + 1 := by
  have hne : List.finRange (n + 1) ≠ [] := by simp
  let p := Walk.ofSupport (List.finRange (n + 1)) hne (isChain_finRange_pathGraph (n + 1))
  refine ⟨_, _, p, Walk.IsPath.mk' ?_, ?_⟩
  · simpa [p, Walk.support_ofSupport] using List.nodup_finRange (n + 1)
  · simp [p, Walk.length_ofSupport]

/-- The complete graph on `n+1` vertices has a path through every vertex. -/
@[category API, AMS 5]
lemma exists_spanning_path_completeGraph (n : ℕ) :
    ∃ (u v : Fin (n + 1)) (p : (⊤ : SimpleGraph (Fin (n + 1))).Walk u v),
      p.IsPath ∧ p.length + 1 = n + 1 := by
  have hne : List.finRange (n + 1) ≠ [] := by simp
  let p := Walk.ofSupport (List.finRange (n + 1)) hne (isChain_finRange_top (n + 1))
  refine ⟨_, _, p, Walk.IsPath.mk' ?_, ?_⟩
  · simpa [p, Walk.support_ofSupport] using List.nodup_finRange (n + 1)
  · simp [p, Walk.length_ofSupport]

/-- A spanning longest path forces every vertex to lie on every longest path. -/
@[category API, AMS 5]
lemma liesOnEveryLongestPath_of_spanning [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    (hspan : ∃ (u v : V) (p : G.Walk u v), p.IsPath ∧ p.length + 1 = Fintype.card V)
    (w : V) : LiesOnEveryLongestPath G w := by
  intro u v p hp
  obtain ⟨u0, v0, p0, hp0, hlen0⟩ := hspan
  have hle : p0.length ≤ p.length := hp.2 u0 v0 p0 hp0
  have hge : p.length + 1 ≤ Fintype.card V := length_add_one_le_card p hp.1
  have : p.length + 1 = Fintype.card V := by omega
  exact mem_support_of_length_add_one_eq_card p hp.1 this w

/-- Every path graph on at least one vertex has a vertex on every longest path. -/
@[category API, AMS 5]
lemma exists_liesOnEveryLongestPath_pathGraph (n : ℕ) :
    ∃ v : Fin (n + 1), LiesOnEveryLongestPath (pathGraph (n + 1)) v := by
  refine ⟨⟨0, Nat.succ_pos n⟩, liesOnEveryLongestPath_of_spanning ?_ _⟩
  simpa using exists_spanning_path_pathGraph n

/-- Every nonempty complete graph has a vertex on every longest path. -/
@[category API, AMS 5]
lemma exists_liesOnEveryLongestPath_completeGraph (n : ℕ) :
    ∃ v : Fin (n + 1), LiesOnEveryLongestPath (⊤ : SimpleGraph (Fin (n + 1))) v := by
  refine ⟨⟨0, Nat.succ_pos n⟩, liesOnEveryLongestPath_of_spanning ?_ _⟩
  simpa using exists_spanning_path_completeGraph n

end ChordalLongestPathTransversal
