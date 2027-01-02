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
# The $5$-cycle double cover conjecture

An *even subgraph* (or *circuit*) of a graph is a subgraph in which every vertex has even
degree, equivalently an edge-disjoint union of cycles. A *$k$-cycle double cover* of a graph is
a collection of at most $k$ even subgraphs such that every edge of the graph lies in exactly two
of them.

Celmins (1984) and Preissmann (1981) conjectured that every bridgeless graph has a $5$-cycle
double cover. The Petersen graph shows that $5$ cannot be replaced by $4$: a cubic graph has a
$4$-cycle double cover if and only if it is $3$-edge-colourable (Jaeger).

The cycle double cover conjecture itself (every bridgeless graph has some cycle double cover)
was proved by OpenAI in 2026, and that proof also yields an $8$-cycle double cover for every
bridgeless graph. Whether $8$ can be reduced to $5$ remains open.

*References:*
* [Pr81] Preissmann, M. (1981). "Sur les colorations des arêtes des graphes cubiques."
  Thèse de doctorat, Université de Grenoble.
* [Ce84] Celmins, U. A. (1984). "On cubic graphs that do not have an edge-$3$-colouring."
  Ph.D. thesis, University of Waterloo.
* [Ja85] Jaeger, F. (1985). "A survey of the cycle double cover conjecture." In *Cycles in
  Graphs*, North-Holland Math. Stud. 115, pp. 1--12.
* [Ex26] (2026). "A proof of the cycle double cover conjecture by OpenAI: An exposition",
  Section 9.2. [arXiv:2607.16356](https://arxiv.org/abs/2607.16356).
-/

@[expose] public section

open SimpleGraph Finset

namespace FiveCycleDoubleCoverConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A finite set of edges `S` is an **even edge set** of `G` if `S` consists of edges of `G`
and every vertex of `G` is incident with an even number of edges of `S`. These are exactly the
edge sets of even subgraphs (edge-disjoint unions of cycles) of `G`. -/
def IsEvenEdgeSet (G : SimpleGraph V) [DecidableRel G.Adj] (S : Finset (Sym2 V)) : Prop :=
  S ⊆ G.edgeFinset ∧ ∀ v : V, Even (S.filter fun e => v ∈ e).card

/-- A list of `k` edge sets `C` is a **`k`-cycle double cover** of `G` if each `C i` is an even
edge set of `G` and every edge of `G` lies in exactly two of the sets `C i`. -/
def IsCycleDoubleCoverOfSize (G : SimpleGraph V) [DecidableRel G.Adj] (k : ℕ)
    (C : Fin k → Finset (Sym2 V)) : Prop :=
  (∀ i, IsEvenEdgeSet G (C i)) ∧
    ∀ e ∈ G.edgeFinset, ((univ : Finset (Fin k)).filter fun i => e ∈ C i).card = 2

/--
**The $5$-cycle double cover conjecture (Preissmann 1981, Celmins 1984).**

Every finite bridgeless graph has a $5$-cycle double cover: five even subgraphs such that every
edge of the graph lies in exactly two of them.

*References:* [Pr81], [Ce84].
-/
@[category research open, AMS 5]
theorem five_cycle_double_cover_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      G.IsBridgeless → ∃ C : Fin 5 → Finset (Sym2 V), IsCycleDoubleCoverOfSize G 5 C := by
  sorry

/-- The empty edge set is even. -/
@[category API, AMS 5]
theorem isEvenEdgeSet_empty (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsEvenEdgeSet G (∅ : Finset (Sym2 V)) := by
  refine ⟨empty_subset _, fun v => ?_⟩
  simp

/-- An edge set in which every vertex is incident with exactly `0` or `2` selected edges, and
which consists of edges of `G`, is even. -/
@[category API, AMS 5]
theorem isEvenEdgeSet_of_card_eq_zero_or_two (G : SimpleGraph V) [DecidableRel G.Adj]
    {S : Finset (Sym2 V)} (hS : S ⊆ G.edgeFinset)
    (h : ∀ v : V, (S.filter fun e => v ∈ e).card = 0 ∨ (S.filter fun e => v ∈ e).card = 2) :
    IsEvenEdgeSet G S := by
  refine ⟨hS, fun v => ?_⟩
  rcases h v with h0 | h2
  · rw [h0]; exact Even.zero
  · rw [h2]; exact ⟨1, rfl⟩


/-- An edgeless graph is bridgeless and has the $5$-cycle double cover consisting of five empty
even subgraphs. -/
@[category test, AMS 5]
theorem five_cycle_double_cover_conjecture.variants.edgeless (G : SimpleGraph V)
    [DecidableRel G.Adj] (h : G.edgeFinset = ∅) :
    G.IsBridgeless ∧ ∃ C : Fin 5 → Finset (Sym2 V), IsCycleDoubleCoverOfSize G 5 C := by
  constructor
  · intro e he
    rw [← mem_edgeFinset, h] at he
    exact absurd he (notMem_empty e)
  · refine ⟨fun _ => ∅, fun _ => isEvenEdgeSet_empty G, fun e he => ?_⟩
    rw [h] at he
    exact absurd he (notMem_empty e)

/-- The edge set of the triangle $K_3$. -/
def k3Edges : Finset (Sym2 (Fin 3)) := (completeGraph (Fin 3)).edgeFinset

/-- The edge set of $K_3$ is an even edge set: every vertex lies on exactly two edges. -/
@[category test, AMS 5]
theorem k3Edges_isEvenEdgeSet : IsEvenEdgeSet (completeGraph (Fin 3)) k3Edges := by
  refine isEvenEdgeSet_of_card_eq_zero_or_two _ (Subset.refl _) fun v => Or.inr ?_
  revert v
  decide

/-- The complete graph $K_3$ is bridgeless. -/
@[category test, AMS 5]
theorem k3_isBridgeless : (completeGraph (Fin 3)).IsBridgeless := by
  intro e
  induction e using Sym2.ind with
  | h u v =>
    intro _ hb
    rw [isBridge_iff] at hb
    revert u v hb
    decide

/-- Taking the triangle $K_3$ twice (and the empty even subgraph three times) is a $5$-cycle
double cover of $K_3$. -/
@[category test, AMS 5]
theorem five_cycle_double_cover_conjecture.variants.k3 :
    ∃ C : Fin 5 → Finset (Sym2 (Fin 3)),
      IsCycleDoubleCoverOfSize (completeGraph (Fin 3)) 5 C := by
  refine ⟨![k3Edges, k3Edges, ∅, ∅, ∅], ?_, ?_⟩
  · intro i
    fin_cases i
    · exact k3Edges_isEvenEdgeSet
    · exact k3Edges_isEvenEdgeSet
    · exact isEvenEdgeSet_empty _
    · exact isEvenEdgeSet_empty _
    · exact isEvenEdgeSet_empty _
  · intro e he
    have he' : e ∈ k3Edges := he
    revert he'
    revert e
    decide

end FiveCycleDoubleCoverConjecture
