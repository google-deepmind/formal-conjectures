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
# The antidirected tree conjecture for digraphs

An *antidirected tree* is an orientation of a tree in which every vertex has indegree $0$ or
outdegree $0$; equivalently, the vertices alternate between sources and sinks along every path.

Addario-Berry, Havet, Linhares Sales, Reed and Thomassé conjectured in 2013 that every digraph
$D$ with $|A(D)| > (k - 2)\,|V(D)|$ contains every antidirected tree of order $k$ as a subgraph.
The bound is best possible: orientations of complete bipartite graphs with one side of size
$k - 2$ can have $(k - 2)n$ arcs while containing no copy of a sufficiently large antidirected
star. The conjecture is a directed analogue of the Erdős–Sós conjecture. It is known for
caterpillars and for digraphs avoiding certain orientations of $K_{2,t}$, and asymptotically in
the dense regime for trees of bounded maximum degree.

*References:*
* [Open Problem Garden] *Antidirected trees in digraphs*.
  [openproblemgarden.org](https://www.openproblemgarden.org/op/antidirected_trees_in_digraphs)
* [ST24] Stein, M. and Trujillo-Negrete, A. (2024). "Antidirected trees in dense digraphs."
  [arXiv:2404.10750](https://arxiv.org/abs/2404.10750)
* [SSW26] Santos, G., Stein, M. and Williams, E. (2026). "Are trees really just butterflies in
  disguise?" [arXiv:2609.09142](https://arxiv.org/abs/2609.09142)
-/

@[expose] public section

open SimpleGraph

namespace AntidirectedTreeConjecture

/-- The **underlying undirected simple graph** of a digraph `D` (loops ignored). -/
def underlyingGraph {V : Type*} (D : Digraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (D.Adj u v ∨ D.Adj v u)
  symm := ⟨fun _ _ h => ⟨h.1.symm, h.2.symm⟩⟩
  loopless := ⟨fun _ h => h.1 rfl⟩

/-- An **antidirected tree**: the underlying graph is a tree, and every vertex has indegree
$0$ or outdegree $0$ in `D`. -/
def IsAntidirectedTree {V : Type*} (D : Digraph V) : Prop :=
  (underlyingGraph D).IsTree ∧ ∀ v, (∀ u, ¬ D.Adj u v) ∨ (∀ w, ¬ D.Adj v w)

/-- The digraph `T` **embeds** in `D`: there is an injective map sending arcs of `T` to arcs
of `D`. -/
def Embeds {W V : Type*} (T : Digraph W) (D : Digraph V) : Prop :=
  ∃ f : W → V, Function.Injective f ∧ ∀ u v, T.Adj u v → D.Adj (f u) (f v)

/-- The number of arcs of a finite digraph. -/
def arcCount {V : Type*} [Fintype V] (D : Digraph V) [DecidableRel D.Adj] : ℕ :=
  (Finset.univ.filter fun p : V × V => D.Adj p.1 p.2).card

/--
**The antidirected tree conjecture** (Addario-Berry, Havet, Linhares Sales, Reed and Thomassé,
2013).

For every `k ≥ 2`, every finite loopless digraph `D` with more than `(k - 2) |V(D)|` arcs contains every
antidirected tree of order `k` as a subgraph.
-/
@[category research open, AMS 5]
theorem antidirected_tree_conjecture :
    ∀ k : ℕ, 2 ≤ k →
      ∀ {V : Type} [Fintype V] (D : Digraph V) [DecidableRel D.Adj],
        (∀ v, ¬ D.Adj v v) →
        (k - 2) * Fintype.card V < arcCount D →
        ∀ {W : Type} [Fintype W] (T : Digraph W),
          Fintype.card W = k → IsAntidirectedTree T → Embeds T D := by
  sorry

/-- The single arc `0 → 1` on `Fin 2`, an antidirected tree of order $2$. -/
def singleArc : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

instance : DecidableRel singleArc.Adj := fun u v =>
  inferInstanceAs (Decidable (u = 0 ∧ v = 1))

/-- The single arc is an antidirected tree. -/
@[category test, AMS 5]
theorem singleArc_isAntidirectedTree : IsAntidirectedTree singleArc := by
  refine ⟨⟨⟨?_⟩, ?_⟩, fun v => ?_⟩
  · intro u v
    by_cases h : u = v
    · subst h; exact SimpleGraph.Reachable.refl u
    · refine SimpleGraph.Adj.reachable ⟨h, ?_⟩
      fin_cases u <;> fin_cases v <;> simp_all [singleArc]
  · intro u p hp
    have hlen := hp.three_le_length
    have hcard : p.support.tail.length ≤ Fintype.card (Fin 2) :=
      List.Nodup.length_le_card hp.support_nodup
    simp only [SimpleGraph.Walk.length_support, List.length_tail, Fintype.card_fin] at hcard
    omega
  · fin_cases v
    · exact Or.inl (fun w => by fin_cases w <;> decide)
    · exact Or.inr (fun u => by fin_cases u <;> decide)

/-- The case `k = 2` holds: a finite digraph with at least one arc contains the single arc. -/
@[category test, AMS 5]
theorem antidirected_tree_case_two {V : Type} [Fintype V] (D : Digraph V)
    [DecidableRel D.Adj] (hloop : ∀ v, ¬ D.Adj v v) (h : 0 < arcCount D) : Embeds singleArc D := by
  unfold arcCount at h
  obtain ⟨p, hp⟩ := Finset.card_pos.mp h
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
  refine ⟨fun i => if i = 0 then p.1 else p.2, ?_, ?_⟩
  · intro a b hab
    have hl : p.1 ≠ p.2 := fun he => hloop p.1 (he ▸ hp)
    fin_cases a <;> fin_cases b <;> simp_all
  · intro a b ⟨ha, hb⟩
    subst ha; subst hb
    simpa using hp

end AntidirectedTreeConjecture
