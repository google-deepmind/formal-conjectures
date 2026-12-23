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
# Chen's integral sum tree conjecture

*References:*
- F. Harary, *Sum graphs over all the integers*, Discrete Math. **124** (1994), 99--105.
- Z. Chen, *Integral sum graphs from identification*, Discrete Math. **181** (1998), 77--90.
- J. A. Gallian, *A dynamic survey of graph labeling*, Electron. J. Combin., Dynamic Survey DS6
  (29th edition, 2026), Section 7.1.
- S.-C. Liaw, D. Kuo, G. Chang, *Integral sum numbers of graphs*, Ars Combin. **54** (1999),
  259–268.
- S. Muthukkumar and K. Rajendran, *Every tree is an integral sum graph*, Commun. Appl. Nonlinear
  Anal. **31** (2024), 404–408.

For a finite set $S$ of integers, the *integral sum graph* $G^+(S)$ has vertex set $S$, with two
distinct vertices $u, v$ adjacent if and only if $u + v \in S$. A graph is an *integral sum graph*
if it is isomorphic to $G^+(S)$ for some finite set $S$ of integers; equivalently, its vertices can
be injectively labelled by integers so that two distinct vertices are adjacent exactly when the
sum of their labels is again a vertex label.

Chen (1998) conjectured that every tree is an integral sum graph. The same conjecture was posed
by Liaw, Kuo and Chang (Ars Combin. **54** (1999), 259–268). The conjecture is known for several
families of trees.

*Status.* Muthukkumar and Rajendran, *Every tree is an integral sum graph*, Commun. Appl. Nonlinear
Anal. **31** (2024), 404–408, claim a proof (Theorem 1), and the 2026 edition of Gallian's survey
reports the problem as solved by Muthukkumar in 2024. That argument labels the vertices of the
larger part of the bipartition by $0, 1, 2, \dots$ and the vertices of the smaller part by
$-1, -2, \dots$. The vertex labelled $0$ is then adjacent to every other vertex, because the sum of
any label $x$ with $0$ is again the label $x$. The path on four vertices has no such vertex, so this
labelling cannot work for it. The argument only shows that the sum of the labels of two adjacent
vertices is again a label, and not the converse. We therefore keep the statement as an open problem.
-/

@[expose] public section

namespace IntegralSumTree

open SimpleGraph

/-- $G$ is an *integral sum graph* if its vertices can be injectively labelled by integers so that
two distinct vertices are adjacent if and only if the sum of their labels is the label of some
vertex. -/
def IsIntegralSumGraph {V : Type*} (G : SimpleGraph V) : Prop :=
  ∃ f : V → ℤ, Function.Injective f ∧
    ∀ u v, u ≠ v → (G.Adj u v ↔ ∃ w, f w = f u + f v)

/--
**Chen's integral sum tree conjecture (1998).** Every tree is an integral sum graph.
-/
@[category research open, AMS 5]
theorem chen_integral_sum_tree {V : Type*} [Fintype V] (T : SimpleGraph V) (hT : T.IsTree) :
    IsIntegralSumGraph T := by
  sorry

/-- The single-vertex tree is an integral sum graph, labelled by $0$. -/
@[category test, AMS 5]
theorem isIntegralSumGraph_single : IsIntegralSumGraph (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨fun _ => 0, fun a b _ => Subsingleton.elim a b, fun u v h => absurd (Subsingleton.elim u v) h⟩

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The path on three vertices is an integral sum graph, via the labels $-2, 0, -1$: the sums
$-2 + 0 = -2$ and $0 + (-1) = -1$ are labels, while $-2 + (-1) = -3$ is not. -/
@[category test, AMS 5]
theorem isIntegralSumGraph_path3 : IsIntegralSumGraph path3 := by
  refine ⟨![-2, 0, -1], by decide, ?_⟩
  unfold path3
  decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The star on four vertices is an integral sum graph, via the labels $0, -3, -4, -5$: the sum of
$0$ and a leaf label is that leaf label, while the sum of two distinct leaf labels is at most
$-7$, which is not a label. -/
@[category test, AMS 5]
theorem isIntegralSumGraph_star4 : IsIntegralSumGraph star4 := by
  refine ⟨![0, -3, -4, -5], by decide, ?_⟩
  unfold star4
  decide

end IntegralSumTree

#print axioms IntegralSumTree.isIntegralSumGraph_single
#print axioms IntegralSumTree.isIntegralSumGraph_path3
#print axioms IntegralSumTree.isIntegralSumGraph_star4
