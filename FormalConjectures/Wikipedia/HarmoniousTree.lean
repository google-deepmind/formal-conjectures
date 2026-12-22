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
# The Graham–Sloane harmonious tree conjecture

*References:*
- [Wikipedia: Graph labeling](https://en.wikipedia.org/wiki/Graph_labeling#Harmonious_labelings)
- R. L. Graham and N. J. A. Sloane, *On additive bases and harmonious graphs*, SIAM J. Algebraic
  Discrete Methods 1 (1980), 382–404.
- A. Müyesser and A. Pokrovskiy, *On the Graham–Sloane harmonious labelling conjecture*,
  [arXiv:2509.05280](https://arxiv.org/abs/2509.05280).

Let $T$ be a tree with $n$ vertices. A *harmonious labeling* of $T$ (in the sense of Graham and
Sloane) is a bijection $f$ from the vertices of $T$ to $\mathbb{Z}/n\mathbb{Z}$ such that the
edge sums $f(u) + f(v)$ are pairwise distinct.

Graham and Sloane conjectured in 1980 that every tree has a harmonious labeling. Müyesser and
Pokrovskiy (2025) proved the conjecture for trees of bounded degree; the general case remains open.

(For general graphs with $m$ edges, a harmonious labeling is an injection of the vertices into
$\mathbb{Z}/m\mathbb{Z}$ whose edge sums are all distinct. For a tree one has $m = n - 1$, and the
definition above is the standard adaptation that lets every vertex receive a distinct label.)
-/

@[expose] public section

namespace HarmoniousTree

open SimpleGraph

/-- The sum $f(u) + f(v)$ of the labels of the endpoints of an edge, as a function on
unordered pairs. -/
def edgeSum {V : Type*} {n : ℕ} (f : V → ZMod n) : Sym2 V → ZMod n :=
  Sym2.lift ⟨fun u v => f u + f v, fun u v => add_comm (f u) (f v)⟩

/-- A graph on $n$ vertices has a *harmonious labeling* if its vertices can be bijectively
labelled by $\mathbb{Z}/n\mathbb{Z}$ so that the edge sums $f(u) + f(v)$ are pairwise
distinct. -/
def HasHarmoniousLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ f : V → ZMod (Fintype.card V), Function.Bijective f ∧
    Set.InjOn (edgeSum f) (G.edgeFinset : Set (Sym2 V))

/--
**The Graham–Sloane harmonious tree conjecture (1980).** Every tree has a harmonious labeling.
-/
@[category research open, AMS 5]
theorem graham_sloane_harmonious_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) : HasHarmoniousLabeling T := by
  sorry

/-- The single-vertex tree has a harmonious labeling. -/
@[category test, AMS 5]
theorem hasHarmoniousLabeling_single : HasHarmoniousLabeling (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · decide
  · decide
  · intro e he
    simp [SimpleGraph.edgeFinset] at he

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The path on three vertices has a harmonious labeling, given by the identity labels. -/
@[category test, AMS 5]
theorem hasHarmoniousLabeling_path3 : HasHarmoniousLabeling path3 := by
  refine ⟨fun v => (v.val : ZMod (Fintype.card (Fin 3))), ?_, ?_⟩
  · rw [Fintype.card_fin]
    decide
  · unfold path3
    decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The star on four vertices has a harmonious labeling, given by the identity labels. -/
@[category test, AMS 5]
theorem hasHarmoniousLabeling_star4 : HasHarmoniousLabeling star4 := by
  refine ⟨fun v => (v.val : ZMod (Fintype.card (Fin 4))), ?_, ?_⟩
  · rw [Fintype.card_fin]
    decide
  · unfold star4
    decide

end HarmoniousTree

#print axioms HarmoniousTree.hasHarmoniousLabeling_single
#print axioms HarmoniousTree.hasHarmoniousLabeling_path3
#print axioms HarmoniousTree.hasHarmoniousLabeling_star4
