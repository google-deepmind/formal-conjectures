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
# The gracious tree conjecture of Grannell, Griggs and Holroyd

*References:*
- M. Grannell, T. Griggs and F. Holroyd, *Modular gracious labelings of trees*, Discrete Math.
  231 (2001), 199–219.
- S. I. El-Zanati, M. J. Kenig and C. Vanden Eynden, *Near $\alpha$-labelings of bipartite graphs*,
  Australas. J. Combin. 21 (2000), 275–285.
- J. A. Gallian, *A dynamic survey of graph labeling*, Electron. J. Combin., Dynamic Survey DS6
  (29th edition, 2026), Section 3.1.

Let $G$ be a bipartite graph with $q$ edges and bipartition $(D, U)$. A *gracious labeling* of
$G$ is a bijection $f$ from the vertices of $G$ to $\{0, 1, \dots, q\}$ such that the edge labels
$f(u) - f(v)$, taken over all edges $uv$ with $u \in U$ and $v \in D$, are exactly
$\{1, 2, \dots, q\}$. Equivalently, a gracious labeling is a graceful labeling in which every
vertex of $D$ receives a smaller label than each of its neighbours. Gracious labelings were
introduced by Grannell, Griggs and Holroyd (2001); the same notion was introduced independently
by El-Zanati, Kenig and Vanden Eynden under the name *near $\alpha$-labeling*.

Grannell, Griggs and Holroyd verified by computer that every tree with at most $20$ edges has a
gracious labeling, and conjectured that every tree has a gracious labeling. Since every gracious
labeling is graceful, this conjecture implies the graceful tree conjecture of Ringel and Kotzig.
Near $\alpha$-labelings are of interest for graph decompositions: a graph with a near
$\alpha$-labeling cyclically decomposes $K_{2nx+1}$ for every $x$. The conjecture remains open.
-/

@[expose] public section

namespace GraciousTree

open SimpleGraph

variable {V : Type*}

/-- The label $|f(u) - f(v)|$ induced on an edge by a vertex labeling `f`, as a function on
unordered pairs. -/
@[category API, AMS 5]
def edgeDiff (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => ((f u : ℤ) - f v).natAbs, fun u v => by
    show ((f u : ℤ) - f v).natAbs = ((f v : ℤ) - f u).natAbs
    rw [← Int.natAbs_neg, neg_sub]⟩

/-- `G` has a *gracious labeling* with "lower" part `D` if `D` and its complement form a
bipartition of `G`, and there is an injective labeling `f` of the vertices by numbers in
`{0, …, q}` (where `q` is the number of edges) such that every vertex of `D` has a smaller label
than each of its neighbours, and the induced edge labels `|f(u) - f(v)|` are exactly
`1, …, q`. -/
@[category API, AMS 5]
def HasGraciousLabelingWith (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj]
    (D : Set V) : Prop :=
  G.IsBipartiteWith D Dᶜ ∧
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ G.edgeFinset.card) ∧
      (∀ u v, G.Adj u v → u ∈ D → f u < f v) ∧
      G.edgeFinset.image (edgeDiff f) = Finset.Icc 1 G.edgeFinset.card

/-- `G` is *gracious* if it has a gracious labeling for some choice of the lower part `D`. -/
@[category API, AMS 5]
def IsGracious (G : SimpleGraph V) [Fintype V] [DecidableRel G.Adj] : Prop :=
  ∃ D : Set V, HasGraciousLabelingWith G D

/--
**The gracious tree conjecture (Grannell–Griggs–Holroyd, 2001).** Every tree has a gracious
labeling.
-/
@[category research open, AMS 5]
theorem gracious_tree_conjecture [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) : IsGracious T := by
  sorry

/-- Every gracious labeling is a graceful labeling: a gracious graph admits an injective labeling
of its vertices by `{0, …, q}` whose induced edge labels are exactly `1, …, q`. -/
@[category API, AMS 5]
theorem IsGracious.exists_graceful [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    (h : IsGracious G) :
    ∃ f : V → ℕ, Function.Injective f ∧ (∀ v, f v ≤ G.edgeFinset.card) ∧
      G.edgeFinset.image (edgeDiff f) = Finset.Icc 1 G.edgeFinset.card := by
  obtain ⟨D, -, f, hf⟩ := h
  exact ⟨f, hf.1, hf.2.1, hf.2.2.2⟩

/-- The single-vertex tree (with no edges) is gracious, labelled by $0$. -/
@[category test, AMS 5]
theorem isGracious_single : IsGracious (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨∅, ⟨⟨by simp, fun {v w} h => by simp at h⟩,
    fun _ => 0, fun a b _ => Subsingleton.elim a b, fun _ => Nat.zero_le _, ?_, ?_⟩⟩
  · intro u v h; simp at h
  · simp [SimpleGraph.edgeFinset]

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The path on three vertices is gracious: with lower part $\{1\}$ and labels
$f(0) = 2$, $f(1) = 0$, $f(2) = 1$, the edge labels are $2$ and $1$. -/
@[category test, AMS 5]
theorem isGracious_path3 : IsGracious path3 := by
  refine ⟨{1}, ⟨⟨disjoint_compl_right, ?_⟩, ![2, 0, 1], by decide, ?_, ?_, ?_⟩⟩ <;> (try unfold path3) <;> decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The star on four vertices is gracious: with the leaves as lower part and labels
$f(0) = 3$, $f(1) = 0$, $f(2) = 1$, $f(3) = 2$, the edge labels are $3, 2, 1$. -/
@[category test, AMS 5]
theorem isGracious_star4 : IsGracious star4 := by
  refine ⟨{1, 2, 3}, ⟨⟨disjoint_compl_right, ?_⟩, ![3, 0, 1, 2], by decide, ?_, ?_, ?_⟩⟩ <;>
    (try unfold star4) <;> decide

/-- The star on four vertices is also gracious with the centre as lower part, using labels
$f(0) = 0$, $f(1) = 1$, $f(2) = 2$, $f(3) = 3$. -/
@[category test, AMS 5]
theorem isGracious_star4_center : HasGraciousLabelingWith star4 {0} := by
  refine ⟨⟨disjoint_compl_right, ?_⟩, ![0, 1, 2, 3], by decide, ?_, ?_, ?_⟩ <;> (try unfold star4) <;> decide

/-- The path $0 - 1 - 2 - 3 - 4$. -/
def path5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 4)}
instance : DecidableRel path5.Adj := by unfold path5; infer_instance

/-- The path on five vertices is gracious: with lower part $\{1, 3\}$ and labels
$0 \mapsto 4$, $1 \mapsto 0$, $2 \mapsto 3$, $3 \mapsto 1$, $4 \mapsto 2$, the edge labels are
$4, 3, 2, 1$. -/
@[category test, AMS 5]
theorem isGracious_path5 : IsGracious path5 := by
  refine ⟨{1, 3}, ⟨⟨disjoint_compl_right, ?_⟩, ![4, 0, 3, 1, 2], by decide, ?_, ?_, ?_⟩⟩ <;>
    (try unfold path5) <;> decide

end GraciousTree
