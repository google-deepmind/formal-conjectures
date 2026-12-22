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
# Lee's edge-graceful tree conjecture

*References:*
- S.-M. Lee, *A conjecture on edge-graceful trees*, Scientia Ser. A Math. Sci. 3 (1989), 45–57.
- S.-P. Lo, *On edge-graceful labelings of graphs*, Congr. Numer. 50 (1985), 231–241.
- J. A. Gallian, *A dynamic survey of graph labeling*, Electron. J. Combin., Dynamic Survey DS6
  (29th edition, 2026), Section 7.3.

An *edge-graceful labeling* of a graph $G$ with $p$ vertices and $q$ edges is a bijection $f$
from the edges of $G$ to $\{1, \dots, q\}$ such that the induced vertex values
$f^+(v) = \sum_{e \ni v} f(e) \pmod p$ are pairwise distinct.

Lee conjectured in 1989 that every tree of odd order is edge-graceful. (By Lo's necessary
condition $q(q+1) \equiv p(p-1)/2 \pmod p$, a tree of even order is never edge-graceful.) The
conjecture has been verified for many families, for example trees of odd order with at most two
vertices of degree two (Meng, 2026), and for all trees of odd order at least $10^{28} + 1$
(Ulyanov, 2026), but it remains open in general.
-/

@[expose] public section

namespace EdgeGracefulTree

open SimpleGraph

/-- The sum of the labels of the edges incident to `v`. -/
def edgeSum {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- `G` is *edge-graceful* if its `q` edges can be labelled bijectively with `1, …, q` so that
the vertex sums, reduced modulo the number `p` of vertices, are pairwise distinct. -/
def IsEdgeGraceful {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ w : Sym2 V → ℕ,
    Set.InjOn w (G.edgeFinset : Set (Sym2 V)) ∧
    (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ G.edgeFinset.card) ∧
    Function.Injective (fun v => edgeSum G w v % Fintype.card V)

/--
**Lee's edge-graceful tree conjecture (1989).** Every tree with an odd number of vertices is
edge-graceful.
-/
@[category research open, AMS 5]
theorem lee_edge_graceful_tree {V : Type*} [Fintype V] [DecidableEq V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hodd : Odd (Fintype.card V)) :
    IsEdgeGraceful T := by
  sorry

/-- The single-vertex tree is edge-graceful. -/
@[category test, AMS 5]
theorem isEdgeGraceful_single : IsEdgeGraceful (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨fun _ => 0, ?_, ?_, ?_⟩ <;> decide

/-- The path $0 - 1 - 2$, with its edges labelled $1$ and $2$: the vertex sums are $1, 3, 2$,
which are $1, 0, 2$ modulo $3$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

@[category test, AMS 5]
theorem isEdgeGraceful_path3 : IsEdgeGraceful path3 := by
  refine ⟨Sym2.lift ⟨fun u v => max u.val v.val, fun u v => max_comm u.val v.val⟩, ?_, ?_, ?_⟩
  all_goals unfold path3
  all_goals decide

/-- The star with centre $0$ and leaves $1, 2, 3, 4$, with its edges labelled $1, 2, 3, 4$:
the vertex sums are $10, 1, 2, 3, 4$, which are $0, 1, 2, 3, 4$ modulo $5$. -/
def star5 : SimpleGraph (Fin 5) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3), s(0, 4)}
instance : DecidableRel star5.Adj := by unfold star5; infer_instance

@[category test, AMS 5]
theorem isEdgeGraceful_star5 : IsEdgeGraceful star5 := by
  refine ⟨Sym2.lift ⟨fun u v => max u.val v.val, fun u v => max_comm u.val v.val⟩, ?_, ?_, ?_⟩
  all_goals unfold star5
  all_goals decide

end EdgeGracefulTree

#print axioms EdgeGracefulTree.isEdgeGraceful_single
#print axioms EdgeGracefulTree.isEdgeGraceful_path3
#print axioms EdgeGracefulTree.isEdgeGraceful_star5
