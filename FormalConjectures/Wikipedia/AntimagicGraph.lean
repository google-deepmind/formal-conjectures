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
# The Hartsfield–Ringel antimagic graph conjecture

*References:*
- [Wikipedia: Graph labeling](https://en.wikipedia.org/wiki/Graph_labeling#Antimagic_labeling)
- N. Hartsfield and G. Ringel, *Pearls in Graph Theory*, Academic Press, 1990.

An *antimagic labeling* of a graph $G$ with $m$ edges is a bijection from the edges of $G$ to
$\{1, \dots, m\}$ such that the *weights* of the vertices are pairwise distinct, where the
weight of a vertex is the sum of the labels of the edges incident to it.

Hartsfield and Ringel conjectured in 1990 that every connected graph other than $K_2$ admits an
antimagic labeling. The conjecture is known for many classes (for example dense graphs, regular
graphs, and trees with at most one vertex of degree two), but remains open in general.
-/

@[expose] public section

namespace AntimagicGraph

open SimpleGraph

/-- The *weight* of a vertex `v` under an edge labeling `w`: the sum of the labels of the edges
incident to `v`. -/
def weight {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (w : Sym2 V → ℕ) (v : V) : ℕ :=
  ∑ e ∈ G.incidenceFinset v, w e

/-- `G` is *antimagic* if its `m` edges can be labelled bijectively with `1, …, m` so that all
vertex weights are distinct. -/
def IsAntimagic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    Prop :=
  ∃ w : Sym2 V → ℕ,
    Set.InjOn w (G.edgeFinset : Set (Sym2 V)) ∧
    (∀ e ∈ G.edgeFinset, 1 ≤ w e ∧ w e ≤ G.edgeFinset.card) ∧
    Function.Injective (weight G w)

/--
**The antimagic graph conjecture (Hartsfield–Ringel, 1990).** Every connected graph other than
$K_2$ is antimagic.
-/
@[category research open, AMS 5]
theorem hartsfield_ringel_antimagic {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.Connected) (hK2 : ¬ Nonempty (G ≃g completeGraph (Fin 2))) :
    IsAntimagic G := by
  sorry

/-- The triangle $K_3$, with edges labelled $1, 2, 3$, has vertex weights $3, 4, 5$. -/
@[category test, AMS 5]
theorem isAntimagic_triangle : IsAntimagic (⊤ : SimpleGraph (Fin 3)) := by
  refine ⟨Sym2.lift ⟨fun u v => 4 - (u.val + v.val), fun u v => by
    show 4 - (u.val + v.val) = 4 - (v.val + u.val); rw [Nat.add_comm]⟩, ?_, ?_, ?_⟩ <;> decide

/-- The path $0 - 1 - 2$, with its edges labelled $1$ and $2$, has vertex weights $1, 3, 2$. -/
@[category test, AMS 5]
theorem isAntimagic_path3 : IsAntimagic (SimpleGraph.fromEdgeSet {s(0, 1), s(1, 2)} :
    SimpleGraph (Fin 3)) := by
  refine ⟨Sym2.lift ⟨fun u v => max u.val v.val, fun u v => max_comm u.val v.val⟩, ?_, ?_, ?_⟩
  all_goals decide

/-- $K_2$ is not antimagic: its two endpoints have the same weight. -/
@[category test, AMS 5]
theorem not_isAntimagic_completeGraph_two : ¬ IsAntimagic (⊤ : SimpleGraph (Fin 2)) := by
  rintro ⟨w, -, -, hinj⟩
  have hi0 : (⊤ : SimpleGraph (Fin 2)).incidenceFinset 0 = {s(0, 1)} := by decide
  have hi1 : (⊤ : SimpleGraph (Fin 2)).incidenceFinset 1 = {s(0, 1)} := by decide
  have h0 : weight (⊤ : SimpleGraph (Fin 2)) w 0 = w s(0, 1) := by rw [weight, hi0, Finset.sum_singleton]
  have h1 : weight (⊤ : SimpleGraph (Fin 2)) w 1 = w s(0, 1) := by rw [weight, hi1, Finset.sum_singleton]
  have := hinj (h0.trans h1.symm)
  exact absurd this (by decide)

end AntimagicGraph

#print axioms AntimagicGraph.isAntimagic_triangle
#print axioms AntimagicGraph.isAntimagic_path3
#print axioms AntimagicGraph.not_isAntimagic_completeGraph_two
