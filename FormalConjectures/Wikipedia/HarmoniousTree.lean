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
  Discrete Methods 1 (1980), 382–404, Sections 3 and 5.
  [PDF](https://mathweb.ucsd.edu/~ronspubs/80_07_harmonious.pdf)
- G. J. Chang, D. F. Hsu, and D. G. Rogers, *Additive variations on a graceful theme: some results
  on harmonious and other related graphs*, Congr. Numer. 32 (1981), 181–197.
- A. Müyesser and A. Pokrovskiy, *On the Graham–Sloane harmonious labelling conjecture*,
  [arXiv:2509.05280](https://arxiv.org/abs/2509.05280) (Conjectures 1.1 and 1.3).

Let $T$ be a tree with $n \ge 2$ vertices and $m = n - 1$ edges. In Graham and Sloane's original
formulation (1980), a *harmonious labeling* of $T$ is a surjection $f : V(T) \to \mathbb{Z}/(n-1)\mathbb{Z}$
(so that exactly one vertex label is repeated) whose induced edge sums $f(u) + f(v)$ are pairwise
distinct in $\mathbb{Z}/(n-1)\mathbb{Z}$. Graham and Sloane conjectured that every tree has such a
labeling.

A stronger bijective variant, attributed to Chang, Hsu, and Rogers (Conjecture 1.3 in
Müyesser–Pokrovskiy), asks for a bijection $f : V(T) \to \mathbb{Z}/n\mathbb{Z}$ whose edge sums
$f(u) + f(v)$ are pairwise distinct in $\mathbb{Z}/n\mathbb{Z}$. As explained following Definition 1.2
of Müyesser–Pokrovskiy, the bijective variant implies the original Graham–Sloane conjecture by
deleting and reinserting a leaf. Müyesser and Pokrovskiy (2025) proved the conjecture for trees of
bounded degree; the general case remains open.
-/

@[expose] public section

namespace HarmoniousTree

open SimpleGraph

/-- The sum $f(u) + f(v)$ of the labels of the endpoints of an edge, as a function on
unordered pairs. -/
def edgeSum {V : Type*} {n : ℕ} (f : V → ZMod n) : Sym2 V → ZMod n :=
  Sym2.lift ⟨fun u v => f u + f v, fun u v => add_comm (f u) (f v)⟩

/-- A graph on $n$ vertices has a *(Graham–Sloane) harmonious tree labeling* if its vertices can be
surjectively labelled by $\mathbb{Z}/(n-1)\mathbb{Z}$ (forcing exactly one repeated vertex label)
so that the edge sums $f(u) + f(v)$ are pairwise distinct. -/
def HasHarmoniousTreeLabeling {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ f : V → ZMod (Fintype.card V - 1), Function.Surjective f ∧
    Set.InjOn (edgeSum f) (G.edgeFinset : Set (Sym2 V))

/-- A graph on $n$ vertices has a *bijective harmonious labeling* (in the sense of Chang–Hsu–Rogers)
if its vertices can be bijectively labelled by $\mathbb{Z}/n\mathbb{Z}$ so that the edge sums
$f(u) + f(v)$ are pairwise distinct. -/
def HasBijectiveHarmoniousLabeling {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Prop :=
  ∃ f : V → ZMod (Fintype.card V), Function.Bijective f ∧
    Set.InjOn (edgeSum f) (G.edgeFinset : Set (Sym2 V))

/--
**The Graham–Sloane harmonious tree conjecture (1980).** Every tree with at least one edge has a
surjective labeling by $\mathbb{Z}/(n-1)\mathbb{Z}$ whose edge sums are pairwise distinct.
-/
@[category research open, AMS 5]
theorem graham_sloane_harmonious_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) (hn : 2 ≤ Fintype.card V) :
    HasHarmoniousTreeLabeling T := by
  sorry

/--
**The Chang–Hsu–Rogers bijective harmonious tree conjecture.** Every tree on $n$ vertices has a
bijective labeling by $\mathbb{Z}/n\mathbb{Z}$ whose edge sums are pairwise distinct.
-/
@[category research open, AMS 5]
theorem chang_hsu_rogers_harmonious_tree {V : Type*} [Fintype V] (T : SimpleGraph V)
    [DecidableRel T.Adj] (hT : T.IsTree) : HasBijectiveHarmoniousLabeling T := by
  sorry

/-- The single-vertex tree has a bijective harmonious labeling. -/
@[category test, AMS 5]
theorem hasBijectiveHarmoniousLabeling_single :
    HasBijectiveHarmoniousLabeling (⊥ : SimpleGraph (Fin 1)) := by
  refine ⟨fun _ => 0, ⟨?_, ?_⟩, ?_⟩
  · decide
  · decide
  · intro e he
    simp [SimpleGraph.edgeFinset] at he

/-- The path $0 - 1 - 2$. -/
def path3 : SimpleGraph (Fin 3) := SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)}
instance : DecidableRel path3.Adj := by unfold path3; infer_instance

/-- The path on three vertices has a Graham–Sloane harmonious tree labeling in $\mathbb{Z}/2\mathbb{Z}$. -/
@[category test, AMS 5]
theorem hasHarmoniousTreeLabeling_path3 : HasHarmoniousTreeLabeling path3 := by
  refine ⟨fun v => if v = 2 then 1 else 0, ?_, ?_⟩
  · rw [Fintype.card_fin]
    decide
  · unfold path3
    decide

/-- The path on three vertices has a bijective harmonious labeling, given by the identity labels. -/
@[category test, AMS 5]
theorem hasBijectiveHarmoniousLabeling_path3 : HasBijectiveHarmoniousLabeling path3 := by
  refine ⟨fun v => (v.val : ZMod (Fintype.card (Fin 3))), ?_, ?_⟩
  · rw [Fintype.card_fin]
    decide
  · unfold path3
    decide

/-- The star with centre $0$ and leaves $1, 2, 3$. -/
def star4 : SimpleGraph (Fin 4) := SimpleGraph.fromEdgeSet {s(0, 1), s(0, 2), s(0, 3)}
instance : DecidableRel star4.Adj := by unfold star4; infer_instance

/-- The star $K_{1,3}$ has a Graham–Sloane harmonious tree labeling in $\mathbb{Z}/3\mathbb{Z}$. -/
@[category test, AMS 5]
theorem hasHarmoniousTreeLabeling_star4 : HasHarmoniousTreeLabeling star4 := by
  refine ⟨fun v => match v with | 0 => 0 | 1 => 0 | 2 => 1 | 3 => 2, ?_, ?_⟩
  · rw [Fintype.card_fin]
    decide
  · unfold star4
    decide

/-- The star $K_{1,3}$ has a bijective harmonious labeling. -/
@[category test, AMS 5]
theorem hasBijectiveHarmoniousLabeling_star4 : HasBijectiveHarmoniousLabeling star4 := by
  refine ⟨fun v => (v.val : ZMod (Fintype.card (Fin 4))), ?_, ?_⟩
  · rw [Fintype.card_fin]
    decide
  · unfold star4
    decide

end HarmoniousTree
