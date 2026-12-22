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
# The super edge-magic tree conjecture

*References:*
- H. Enomoto, A. Lladó, T. Nakamigawa and G. Ringel, *Super edge-magic graphs*, SUT J. Math.
  **34** (1998), 105--109.
- J. A. Gallian, *A dynamic survey of graph labeling*, Electron. J. Combin., Dynamic Survey DS6
  (29th edition, 2026), Section 5.2.
- [Wikipedia: Edge-magic graph](https://en.wikipedia.org/wiki/Edge-magic_graph)

Let $G$ be a graph with $p$ vertices and $q$ edges. An *edge-magic total labeling* of $G$ is a
bijection $f$ from the vertices and edges of $G$ to $\lbrace 1, 2, \dots, p + q \rbrace$ such that
$f(u) + f(v) + f(uv)$ is the same for every edge $uv$. The labeling is *super* if the vertices
receive the labels $1, 2, \dots, p$.

Enomoto, Lladó, Nakamigawa and Ringel (1998) conjectured that every tree has a super edge-magic
total labeling. The conjecture has been verified for small trees and is known for many families
of trees, but it remains open in general.
-/

@[expose] public section

namespace SuperEdgeMagicTree

open SimpleGraph

/-- The sum $f(u) + f(v)$ of the endpoint labels of an edge, as a function on unordered pairs. -/
def endSum {V : Type*} (f : V → ℕ) : Sym2 V → ℕ :=
  Sym2.lift ⟨fun u v => f u + f v, fun u v => Nat.add_comm (f u) (f v)⟩

/-- $G$ has a *super edge-magic total labeling* if its $p$ vertices can be labelled bijectively
with $1, \dots, p$ and its $q$ edges bijectively with $p + 1, \dots, p + q$ so that
$f(u) + f(v) + f(uv)$ is constant over all edges $uv$. -/
def HasSuperEdgeMagicTotalLabeling {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ (fv : V → ℕ) (fe : Sym2 V → ℕ),
    Function.Injective fv ∧ (∀ v, 1 ≤ fv v ∧ fv v ≤ Fintype.card V) ∧
    (∀ e₁ ∈ G.edgeSet, ∀ e₂ ∈ G.edgeSet, fe e₁ = fe e₂ → e₁ = e₂) ∧
    (∀ e ∈ G.edgeSet, Fintype.card V < fe e ∧
      fe e ≤ Fintype.card V + G.edgeFinset.card) ∧
    ∃ k, ∀ e ∈ G.edgeSet, endSum fv e + fe e = k

/--
**The super edge-magic tree conjecture (Enomoto–Lladó–Nakamigawa–Ringel, 1998).** Every tree
has a super edge-magic total labeling.
-/
@[category research open, AMS 5]
theorem super_edge_magic_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) : HasSuperEdgeMagicTotalLabeling T := by
  sorry

/-- The single-vertex tree (with no edges) is super edge-magic, labelled by $1$. -/
@[category test, AMS 5]
theorem hasSuperEdgeMagicTotalLabeling_single :
    HasSuperEdgeMagicTotalLabeling (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨fun _ => 1, fun _ => 0, fun a b _ => Subsingleton.elim a b, by decide, ?_, ?_, 0, ?_⟩
  · intro e he; simp [SimpleGraph.edgeSet] at he
  · intro e he; simp [SimpleGraph.edgeSet] at he
  · intro e he; simp [SimpleGraph.edgeSet] at he

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The edge labeling of the path on three vertices: the edge $01$ gets $5$ and the edge
$12$ gets $4$. -/
def path3EdgeLabel : Sym2 (Fin 3) → ℕ :=
  Sym2.lift ⟨fun u v => if u.val + v.val = 1 then 5 else 4, fun u v => by
    show (if u.val + v.val = 1 then 5 else 4) = if v.val + u.val = 1 then 5 else 4
    rw [Nat.add_comm]⟩

/-- The path on three vertices is super edge-magic, via the vertex labels $1, 3, 2$ and the edge
labels $5$ (on $01$) and $4$ (on $12$), with magic constant $9$. -/
@[category test, AMS 5]
theorem hasSuperEdgeMagicTotalLabeling_path3 : HasSuperEdgeMagicTotalLabeling path3 := by
  refine ⟨![1, 3, 2], path3EdgeLabel, by decide, by decide, ?_, ?_, 9, ?_⟩ <;>
    unfold path3 <;> decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The edge labeling of the star on four vertices: the edge from the centre to leaf $i$ gets
$8 - i$. -/
def star4EdgeLabel : Sym2 (Fin 4) → ℕ :=
  Sym2.lift ⟨fun u v => 8 - (u.val + v.val), fun u v => by
    show 8 - (u.val + v.val) = 8 - (v.val + u.val)
    rw [Nat.add_comm]⟩

/-- The star on four vertices is super edge-magic, via the vertex labels $1, 2, 3, 4$ (centre
$1$) and the edge labels $7, 6, 5$, with magic constant $10$. -/
@[category test, AMS 5]
theorem hasSuperEdgeMagicTotalLabeling_star4 : HasSuperEdgeMagicTotalLabeling star4 := by
  refine ⟨![1, 2, 3, 4], star4EdgeLabel, by decide, by decide, ?_, ?_, 10, ?_⟩ <;>
    unfold star4 <;> decide

end SuperEdgeMagicTree

#print axioms SuperEdgeMagicTree.hasSuperEdgeMagicTotalLabeling_single
#print axioms SuperEdgeMagicTree.hasSuperEdgeMagicTotalLabeling_path3
#print axioms SuperEdgeMagicTree.hasSuperEdgeMagicTotalLabeling_star4
