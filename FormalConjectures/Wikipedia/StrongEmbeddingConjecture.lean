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
# The strong embedding conjecture

An embedding of a graph on a surface is *strong* if it is a $2$-cell embedding (every face is an
open disk) and the boundary of every face is a cycle of the graph. The *strong embedding
conjecture* asserts that every $2$-connected graph has a strong embedding on some surface. It
strengthens the cycle double cover conjecture, which follows by taking the face boundaries; the
cycle double cover conjecture was proved by OpenAI in 2026, but the strong embedding conjecture
remains open.

Combinatorially, the face boundaries of a strong embedding form a cycle double cover with an
extra property at every vertex: the faces around a vertex $v$ link the edges incident with $v$
into a single cyclic order. We encode this by the *link graph* of $v$: its vertices are the edges
incident with $v$, and two of them are adjacent when some cycle of the cover contains both. The
cover comes from a strong embedding exactly when this link graph is connected at every vertex.

*References:*
* [Ja85] Jaeger, F. (1985). "A survey of the cycle double cover conjecture." In *Cycles in
  Graphs*, North-Holland Math. Stud. 115, pp. 1--12.
* [Zh12] Zhang, C.-Q. (2012). *Circuit Double Cover of Graphs*. London Math. Soc. Lecture Note
  Ser. 399, Cambridge University Press.
* [Ex26] (2026). "A proof of the cycle double cover conjecture by OpenAI: An exposition."
  [arXiv:2607.16356](https://arxiv.org/abs/2607.16356).
* [Wikipedia](https://en.wikipedia.org/wiki/Cycle_double_cover)
-/

@[expose] public section

open SimpleGraph

namespace StrongEmbeddingConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

open Classical in
/-- A multiset of cycles $C$ is a **cycle double cover** of $G$ if every edge of $G$ lies on
exactly two of the cycles (counted with multiplicity in $C$). -/
def IsCycleDoubleCover (G : SimpleGraph V) [DecidableRel G.Adj] (C : Multiset (Cycle G)) : Prop :=
  ∀ e ∈ G.edgeFinset, (C.filter fun c => e ∈ c.edges).card = 2

open Classical in
/-- The **link graph** of a vertex $v$ with respect to a family $C$ of cycles: its vertices are
the edges of $G$ incident with $v$, and two distinct such edges are adjacent when some cycle of
$C$ contains both of them. -/
def linkGraph (G : SimpleGraph V) (C : Multiset (Cycle G)) (v : V) :
    SimpleGraph (G.incidenceSet v) where
  Adj e f := e ≠ f ∧ ∃ c ∈ C, (e : Sym2 V) ∈ c.edges ∧ (f : Sym2 V) ∈ c.edges
  symm := ⟨fun _ _ ⟨hne, c, hc, h1, h2⟩ => ⟨hne.symm, c, hc, h2, h1⟩⟩
  loopless := ⟨fun _ ⟨h, _⟩ => h rfl⟩

open Classical in
/-- A cycle double cover $C$ of $G$ is **locally cyclic** if at every vertex $v$ incident with at
least one edge, the link graph of $v$ is connected: the cycles of $C$ through $v$ arrange the
edges at $v$ in a single cyclic order, as the faces around $v$ in a surface embedding do. -/
def IsLocallyCyclic (G : SimpleGraph V) (C : Multiset (Cycle G)) : Prop :=
  ∀ v, (G.incidenceSet v).Nonempty → (linkGraph G C v).Connected

/--
**The strong embedding conjecture.**

Every finite $2$-connected graph has a strong embedding on some surface; combinatorially, it has
a cycle double cover that is locally cyclic at every vertex.

*Reference:* [Ja85], [Ex26].
-/
@[category research open, AMS 5]
theorem strong_embedding_conjecture (G : SimpleGraph V) [DecidableRel G.Adj]
    (hG : G.IsKConnected 2) :
    ∃ C : Multiset (Cycle G), IsCycleDoubleCover G C ∧ IsLocallyCyclic G C := by
  sorry

/-- The empty family of cycles is a cycle double cover exactly of the graphs with no edges. -/
@[category API, AMS 5]
theorem isCycleDoubleCover_zero_iff (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsCycleDoubleCover G 0 ↔ G.edgeFinset = ∅ := by
  simp [IsCycleDoubleCover, Finset.eq_empty_iff_forall_notMem]

omit [Fintype V] [DecidableEq V] in
/-- If every cycle of $C$ contains both distinct edges $e$ and $f$ incident with $v$, and $C$ is
nonempty, then $e$ and $f$ are adjacent in the link graph of $v$. -/
@[category API, AMS 5]
theorem linkGraph_adj_of_forall_mem {G : SimpleGraph V} {C : Multiset (Cycle G)} {v : V}
    {e f : G.incidenceSet v} (hne : e ≠ f) (hC : C ≠ 0)
    (he : ∀ c ∈ C, (e : Sym2 V) ∈ c.edges) (hf : ∀ c ∈ C, (f : Sym2 V) ∈ c.edges) :
    (linkGraph G C v).Adj e f := by
  classical
  obtain ⟨c, hc⟩ := Multiset.exists_mem_of_ne_zero hC
  exact ⟨hne, c, hc, he c hc, hf c hc⟩

/-- The triangle `0 → 1 → 2 → 0` as a cycle of `K₃`. -/
@[category API, AMS 5]
private def k3Cycle : Cycle (completeGraph (Fin 3)) where
  base := 0
  walk := Walk.cons (by decide : (completeGraph (Fin 3)).Adj 0 1)
    (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 1 2)
      (Walk.cons (by decide : (completeGraph (Fin 3)).Adj 2 0) Walk.nil))
  isCycle := by
    rw [Walk.isCycle_def, Walk.isTrail_def]
    exact ⟨by decide, by simp, by decide⟩

/-- Every edge of `K₃` lies on the triangle `k3Cycle`. -/
@[category API, AMS 5]
private theorem k3_edge_mem (e : Sym2 (Fin 3)) (he : e ∈ (completeGraph (Fin 3)).edgeSet) :
    e ∈ k3Cycle.edges := by
  induction e using Sym2.ind with
  | h a b =>
    rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
    fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | decide

/-- The complete graph $K_3$ is $2$-connected. -/
@[category test, AMS 5]
theorem k3_isKConnected_two : (completeGraph (Fin 3)).IsKConnected 2 := by
  refine ⟨by decide, fun S hS => ?_⟩
  have hS1 : S.card ≤ 1 := by omega
  have hcard : 1 < Fintype.card ↥((S : Set (Fin 3))ᶜ) := by
    rw [Fintype.card_compl_set, Fintype.card_fin]
    have hle : Fintype.card ↥(S : Set (Fin 3)) ≤ 1 := by simpa using hS1
    omega
  have : Nontrivial ↥((S : Set (Fin 3))ᶜ) := Fintype.one_lt_card_iff_nontrivial.mp hcard
  rw [induce_top]
  exact connected_top

/-- At every vertex of $K_3$, exactly two edges are incident, so the link graph has two
vertices. -/
@[category test, AMS 5]
theorem k3_incidenceSet_card (v : Fin 3) :
    Fintype.card ((completeGraph (Fin 3)).incidenceSet v) = 2 := by
  fin_cases v <;> decide

/-- Every cycle in the family `{k3Cycle, k3Cycle}` is `k3Cycle`, so it contains every edge of
$K_3$. -/
@[category API, AMS 5]
private theorem k3_pair_edge_mem (f : Sym2 (Fin 3)) (hf : f ∈ (completeGraph (Fin 3)).edgeSet) :
    ∀ c ∈ ({k3Cycle, k3Cycle} : Multiset (Cycle (completeGraph (Fin 3)))), f ∈ c.edges := by
  intro c hc
  have : c = k3Cycle := by
    rcases Multiset.mem_cons.mp hc with h | h
    · exact h
    · exact Multiset.mem_singleton.mp h
  subst this
  exact k3_edge_mem f hf

/-- The triangle, taken twice, is a locally cyclic cycle double cover of $K_3$: this is the
strong embedding of $K_3$ on the sphere, whose two faces are bounded by the triangle. -/
@[category test, AMS 5]
theorem strong_embedding_conjecture.variants.k3 :
    ∃ C : Multiset (Cycle (completeGraph (Fin 3))),
      IsCycleDoubleCover (completeGraph (Fin 3)) C ∧
        IsLocallyCyclic (completeGraph (Fin 3)) C := by
  classical
  refine ⟨{k3Cycle, k3Cycle}, fun e he => ?_, fun v hv => ?_⟩
  · have hmem : e ∈ k3Cycle.edges := k3_edge_mem e (mem_edgeFinset.mp he)
    show (Multiset.filter (fun c => e ∈ c.edges) ({k3Cycle, k3Cycle} : Multiset _)).card = 2
    have h1 := Multiset.filter_cons_of_pos (p := fun c : Cycle (completeGraph (Fin 3)) =>
      e ∈ c.edges) (k3Cycle ::ₘ 0) hmem
    have h2 := Multiset.filter_cons_of_pos (p := fun c : Cycle (completeGraph (Fin 3)) =>
      e ∈ c.edges) (0 : Multiset (Cycle (completeGraph (Fin 3)))) hmem
    rw [show ({k3Cycle, k3Cycle} : Multiset (Cycle (completeGraph (Fin 3)))) =
      k3Cycle ::ₘ k3Cycle ::ₘ 0 from rfl, h1, h2, Multiset.filter_zero]
    rfl
  · have hne0 : ({k3Cycle, k3Cycle} : Multiset (Cycle (completeGraph (Fin 3)))) ≠ 0 := by decide
    have : Nontrivial ((completeGraph (Fin 3)).incidenceSet v) :=
      Fintype.one_lt_card_iff_nontrivial.mp (by rw [k3_incidenceSet_card]; decide)
    refine ⟨fun e f => ?_⟩
    by_cases hef : e = f
    · subst hef; exact Reachable.refl _
    · exact (linkGraph_adj_of_forall_mem hef hne0
        (k3_pair_edge_mem e ((completeGraph (Fin 3)).incidenceSet_subset v e.2))
        (k3_pair_edge_mem f ((completeGraph (Fin 3)).incidenceSet_subset v f.2))).reachable

end StrongEmbeddingConjecture
