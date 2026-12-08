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
# The imbalance conjecture

The imbalance of an edge $uv$ of a graph $G$ is $|\deg u - \deg v|$. The imbalance sequence $M_G$
is the multiset of the imbalances of all edges of $G$. A multiset of natural numbers is graphic if
it is the multiset of vertex degrees of some finite simple graph. A graph is imbalance graphic if
its imbalance sequence is graphic.

Kozerenko and Skochko conjectured that a graph is imbalance graphic if every edge has positive
imbalance [KS14]. The conjecture has been verified for all graphs with at most $12$ vertices
[KS23]. A proof has been claimed in a 2026 preprint [SY26].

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

/--
The imbalance conjecture: if every edge of $G$ has positive imbalance, then $G$ is imbalance
graphic [KS14], [KS23, Conjecture 5.5].
-/
@[category research open, AMS 5]
theorem imbalance_conjecture (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : ∀ u v, G.Adj u v → G.degree u ≠ G.degree v) : IsImbalanceGraphic G := by
  sorry

/--
Every tree is imbalance graphic [KS14], [KS23, Corollary 3.3].
-/
@[category research solved, AMS 5]
theorem imbalance_conjecture.variants.trees (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsTree) : IsImbalanceGraphic G := by
  sorry

/--
Every connected unicyclic graph is imbalance graphic [KS23, Theorem 3.4].
-/
@[category research solved, AMS 5]
theorem imbalance_conjecture.variants.unicyclic (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.Connected) (hcard : G.edgeFinset.card = Fintype.card V) :
    IsImbalanceGraphic G := by
  sorry

/--
Kozerenko and Skochko also conjectured that $G$ is imbalance graphic if
$I(G) \ge 2|E(G)|$, where $I(G)$ is the sum of all edge imbalances. This is false: for every
$c > 0$ there is a graph that is not imbalance graphic with $I(G) \ge c \, |E(G)|$
[KS23, Proposition 5.4].
-/
@[category research solved, AMS 5]
theorem imbalance_conjecture.variants.mean_imbalance (c : ℝ) (hc : 0 < c) :
    ∃ (n : ℕ) (G : SimpleGraph (Fin n)) (_ : DecidableRel G.Adj), ¬ IsImbalanceGraphic G ∧
      c * G.edgeFinset.card ≤ (imbalanceMultiset G).sum := by
  sorry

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
