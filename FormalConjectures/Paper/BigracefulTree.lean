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
# The bigraceful tree conjecture of Ringel, Lladó and Serra

*References:*
- G. Ringel, A. S. Lladó and O. Serra, *Decomposition of complete bipartite graphs into trees*,
  DMAT Research Report 11/96, Univ. Politècnica de Catalunya, 1996.
- J. A. Gallian, *A dynamic survey of graph labeling*, Electron. J. Combin., Dynamic Survey DS6
  (29th edition, 2026), Section 3.1.

Let $T$ be a tree with $n$ edges (so $n + 1$ vertices) and bipartition $(A, B)$. A labeling $f$
of the vertices of $T$ by elements of $\{1, 2, \dots, n\}$ is a *bigraceful labeling* if $f$ is
injective on $A$, injective on $B$, and the edge labels $f(y) - f(x)$, taken over all edges $yx$
with $y \in B$ and $x \in A$, are exactly $\{0, 1, 2, \dots, n - 1\}$.

Ringel, Lladó and Serra introduced bigraceful labelings in their approach to Ringel's conjecture
that $K_{n,n}$ can be decomposed into $n$ copies of any tree with $n$ edges. (This bipartite
decomposition problem is still open; the results of Montgomery, Pokrovskiy and Sudakov and of
Keevash and Staden settle the different problem of decomposing the complete graph $K_{2n+1}$
for sufficiently large $n$.)
They showed that
lobsters, trees of diameter at most five, spiders with equal-length legs and complete $d$-ary
trees for odd $d$ are bigraceful, and that every tree becomes bigraceful after adding sufficiently
many leaves at a suitable vertex. They conjectured that all trees are bigraceful. (The same word
*bigraceful* is used by Gnanajothi for a different notion, namely graphs that are graceful
together with their line graphs.) The conjecture remains open.
-/

@[expose] public section

namespace BigracefulTree

open SimpleGraph

variable {V : Type*} [DecidableEq V]

/-- The label $f(y) - f(x)$, where $x$ is the endpoint in the part `A` and $y$ the endpoint in
the other part, induced on an edge by a vertex labeling `f`. On pairs with neither or both
endpoints in `A` (which do not occur for edges when `A` is one side of a bipartition) the value
is $|f(u) - f(v)|$. -/
@[category API, AMS 5]
def edgeLabel (A : Finset V) (f : V → ℤ) : Sym2 V → ℤ :=
  Sym2.lift ⟨fun u v =>
    if u ∈ A then (if v ∈ A then |f u - f v| else f v - f u)
    else (if v ∈ A then f u - f v else |f u - f v|), fun u v => by
    dsimp only
    by_cases hu : u ∈ A <;> by_cases hv : v ∈ A <;> simp [hu, hv, abs_sub_comm]⟩

/-- `T` has a *bigraceful labeling* with respect to the part `A` if `A` and its complement form a
bipartition of `T`, and there is a labeling $f$ of the vertices with values in
$\{1, \dots, n\}$ (where $n$ is the number of edges) that is injective on `A` and on its
complement, such that the edge labels $f(y) - f(x)$, with $x \in A$, are exactly
$\{0, 1, \dots, n - 1\}$. -/
@[category API, AMS 5]
def HasBigracefulLabelingWith (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj]
    (A : Finset V) : Prop :=
  T.IsBipartiteWith A (Aᶜ : Finset V) ∧
    ∃ f : V → ℤ, (∀ v, 1 ≤ f v ∧ f v ≤ T.edgeFinset.card) ∧
      Set.InjOn f A ∧ Set.InjOn f (Aᶜ : Finset V) ∧
      T.edgeFinset.image (edgeLabel A f) = (Finset.range T.edgeFinset.card).image (Nat.cast : ℕ → ℤ)

/-- A tree is *bigraceful* if it has a bigraceful labeling for some choice of the part `A`. -/
@[category API, AMS 5]
def IsBigraceful (T : SimpleGraph V) [Fintype V] [DecidableRel T.Adj] : Prop :=
  ∃ A : Finset V, HasBigracefulLabelingWith T A

/--
**The bigraceful tree conjecture (Ringel–Lladó–Serra, 1996).** Every tree with at least one edge
is bigraceful.
-/
@[category research open, AMS 5]
theorem bigraceful_tree_conjecture [Fintype V] (T : SimpleGraph V) [DecidableRel T.Adj]
    (hT : T.IsTree) (hn : 1 ≤ T.edgeFinset.card) : IsBigraceful T := by
  sorry

/-- On an edge `s(u, v)` whose endpoint `u` lies in `A` and whose endpoint `v` does not, the edge
label is `f v - f u`. -/
@[category API, AMS 5]
theorem edgeLabel_of_mem {A : Finset V} {f : V → ℤ} {u v : V} (hu : u ∈ A) (hv : v ∉ A) :
    edgeLabel A f s(u, v) = f v - f u := by
  simp [edgeLabel, Sym2.lift_mk, hu, hv]

/-- The path $0 - 1$. -/
def path2 : SimpleGraph (Fin 2) := SimpleGraph.fromEdgeSet {s(0, 1)}
instance : DecidableRel path2.Adj := by unfold path2; infer_instance

/-- The single edge is bigraceful: both endpoints get label $1$, giving the edge label $0$. -/
@[category test, AMS 5]
theorem isBigraceful_path2 : IsBigraceful path2 := by
  refine ⟨{0}, ⟨by rw [Finset.coe_compl]; exact disjoint_compl_right, ?_⟩, fun _ => 1, ?_, ?_, ?_, ?_⟩ <;>
    (try unfold path2) <;> decide

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The path on three vertices is bigraceful: with $A = \{0, 2\}$ and labels
$f(0) = 1$, $f(1) = 2$, $f(2) = 2$, the edge labels are $1$ and $0$. -/
@[category test, AMS 5]
theorem isBigraceful_path3 : IsBigraceful path3 := by
  refine ⟨{0, 2}, ⟨by rw [Finset.coe_compl]; exact disjoint_compl_right, ?_⟩, ![1, 2, 2], ?_, ?_, ?_, ?_⟩ <;>
    (try unfold path3) <;> decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The star on four vertices is bigraceful: with $A = \{0\}$ and labels
$f(0) = 1$, $f(1) = 1$, $f(2) = 2$, $f(3) = 3$, the edge labels are $0, 1, 2$. -/
@[category test, AMS 5]
theorem isBigraceful_star4 : IsBigraceful star4 := by
  refine ⟨{0}, ⟨by rw [Finset.coe_compl]; exact disjoint_compl_right, ?_⟩, ![1, 1, 2, 3], ?_, ?_, ?_, ?_⟩ <;>
    (try unfold star4) <;> decide

/-- The path $0 - 1 - 2 - 3 - 4$. -/
def path5 : SimpleGraph (Fin 5) :=
  SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2), s(2, 3), s(3, 4)}
instance : DecidableRel path5.Adj := by unfold path5; infer_instance

/-- The path on five vertices is bigraceful: with $A = \{0, 2, 4\}$ and labels
$f(0) = 2$, $f(1) = 3$, $f(2) = 1$, $f(3) = 4$, $f(4) = 4$, the edge labels are
$1, 2, 3, 0$. -/
@[category test, AMS 5]
theorem isBigraceful_path5 : IsBigraceful path5 := by
  refine ⟨{0, 2, 4}, ⟨by rw [Finset.coe_compl]; exact disjoint_compl_right, ?_⟩, ![2, 3, 1, 4, 4], ?_, ?_, ?_, ?_⟩ <;>
    (try unfold path5) <;> decide

end BigracefulTree
