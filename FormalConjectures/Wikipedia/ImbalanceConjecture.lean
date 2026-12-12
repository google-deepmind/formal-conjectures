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
# Imbalance graphic line graphs of trees

The imbalance of an edge $uv$ of a graph $G$ is $|\deg u - \deg v|$. The imbalance sequence $M_G$
is the multiset of the imbalances of all edges of $G$. A multiset of natural numbers is graphic if
it is the multiset of vertex degrees of some finite simple graph. A graph is imbalance graphic if
its imbalance sequence is graphic.

Kozerenko and Skochko conjectured that a graph is imbalance graphic if every edge has positive
imbalance [KS14]. Schreib and Yavari proved this conjecture [SY26]. Trees and unicyclic graphs
are imbalance graphic [KS23]. Kozerenko and Serdiuk conjectured that every block graph is
imbalance graphic, and in particular that the line graph of every tree is imbalance graphic
[KS23, Conjectures 5.1 and 5.2]. The line-graph conjecture has been verified for all line graphs
of trees with at most $21$ vertices [KS23].

*References:*
- [Wikipedia](https://en.wikipedia.org/wiki/Imbalance_conjecture)
- [KS14] Kozerenko, S. and Skochko, V., *On graphs with graphic imbalance sequences*.
  Algebra Discrete Math. 18 (2014), 97-108.
- [KS23] Kozerenko, S. and Serdiuk, A., *New results on imbalance graphic graphs*.
  Opuscula Math. 43 (2023), 81-100.
- [SY26] Schreib, J. A. and Yavari, Y., *A proof of the imbalance conjecture*.
  [arXiv:2608.09191](https://arxiv.org/abs/2608.09191) (2026).
-/

@[expose] public section

open SimpleGraph

namespace ImbalanceConjecture

variable {V : Type*} [Fintype V]

/-- The imbalance sequence of `G`: the multiset of `|deg u - deg v|` over all edges `uv`. -/
def imbalanceMultiset (G : SimpleGraph V) [DecidableRel G.Adj] : Multiset ℕ :=
  G.edgeFinset.val.map
    (Sym2.lift ⟨fun u v ↦ Nat.dist (G.degree u) (G.degree v), fun _ _ ↦ Nat.dist_comm _ _⟩)

/-- A multiset of natural numbers is graphic if it is the multiset of vertex degrees of some
finite simple graph. -/
def IsGraphic (M : Multiset ℕ) : Prop :=
  ∃ (n : ℕ) (H : SimpleGraph (Fin n)) (_ : DecidableRel H.Adj),
    Finset.univ.val.map (fun v ↦ H.degree v) = M

/-- `G` is imbalance graphic if its imbalance sequence is graphic. -/
def IsImbalanceGraphic (G : SimpleGraph V) [DecidableRel G.Adj] : Prop :=
  IsGraphic (imbalanceMultiset G)

/-- Sanity check: a graph without edges is imbalance graphic. -/
@[category test, AMS 5]
theorem isImbalanceGraphic_bot : IsImbalanceGraphic (⊥ : SimpleGraph V) :=
  ⟨0, ⊥, inferInstance, by simp [imbalanceMultiset]⟩

open scoped Classical in
/--
The line graph of every tree is imbalance graphic [KS23, Conjecture 5.2]. This is a weaker form
of their conjecture that every block graph is imbalance graphic.
-/
@[category research open, AMS 5]
theorem line_graph_of_tree (G : SimpleGraph V) (hG : G.IsTree) :
    IsImbalanceGraphic G.lineGraph := by
  sorry

end ImbalanceConjecture
