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
# Graham's tree reconstruction conjecture

*References:*
* [Open Problem Garden](
  https://www.openproblemgarden.org/op/grahams_conjecture_on_tree_reconstruction)
* [GR01] Godsil, C. and Royle, G. (2001). *Algebraic Graph Theory*. Graduate Texts in
  Mathematics 207, Springer, p. 18.
* [CKS11] Cooper, J., Kay, B. and Swifton, A. (2011). Graham's tree reconstruction
  conjecture and a Waring-type problem on partitions.
  [arXiv:1109.0522](https://arxiv.org/abs/1109.0522).
* [WZ25] Weatherspoon, K. and Zeilberger, D. (2025). "An Experimental Note on Graham's Tree
  Reconstruction Conjecture."
-/

@[expose] public section

open SimpleGraph

namespace GrahamTreeReconstructionConjecture

/-- A graph bundled with its vertex type. -/
abbrev BundledGraph := Σ V : Type, SimpleGraph V

/-- The line graph of a bundled graph. -/
def line (X : BundledGraph) : BundledGraph :=
  ⟨X.2.edgeSet, X.2.lineGraph⟩

/-- The `j`-th iterated line graph of a bundled graph. -/
def iterLine : ℕ → BundledGraph → BundledGraph
  | 0, X => X
  | j + 1, X => iterLine j (line X)

/-- The number of vertices of a bundled graph. -/
noncomputable def order (X : BundledGraph) : ℕ :=
  Nat.card X.1

/-- The **Graham sequence** of `G`: the numbers of vertices of $G$, $L(G)$, $L(L(G))$, and so
on. -/
noncomputable def grahamSequence {V : Type} (G : SimpleGraph V) (j : ℕ) : ℕ :=
  order (iterLine j ⟨V, G⟩)

/--
**Graham's tree reconstruction conjecture** ([CKS11, Conjecture 1](https://arxiv.org/html/1109.0522#S1)).

A tree is uniquely determined, up to isomorphism, by the sequence of numbers of vertices of its
iterated line graphs $|V(G)|, |V(L(G))|, |V(L(L(G)))|, \ldots$.
-/
@[category research open, AMS 5]
theorem graham_tree_reconstruction_conjecture {V W : Type} [Fintype V] [Fintype W]
    (G : SimpleGraph V) (H : SimpleGraph W) (hG : G.IsTree) (hH : H.IsTree)
    (h : ∀ j, grahamSequence G j = grahamSequence H j) :
    Nonempty (G ≃g H) := by
  sorry

/-- The first term of the Graham sequence is the number of vertices. -/
@[category test, AMS 5]
theorem grahamSequence_zero {V : Type} [Fintype V] (G : SimpleGraph V) :
    grahamSequence G 0 = Nat.card V := rfl

/-- The second term of the Graham sequence is the number of edges. -/
@[category test, AMS 5]
theorem grahamSequence_one {V : Type} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    grahamSequence G 1 = G.edgeFinset.card := by
  show Nat.card G.edgeSet = G.edgeFinset.card
  rw [Nat.card_eq_fintype_card, card_edgeSet]

/-- A tree on $n$ vertices has Graham sequence starting $n, n - 1$. -/
@[category test, AMS 5]
theorem grahamSequence_one_of_isTree {V : Type} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsTree) :
    grahamSequence G 1 + 1 = Nat.card V := by
  rw [grahamSequence_one]
  rw [Nat.card_eq_fintype_card]
  exact hG.card_edgeFinset

end GrahamTreeReconstructionConjecture
