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
# The Zhang–Liu–Wang adjacent vertex distinguishing edge coloring conjecture

A proper edge coloring is *adjacent vertex distinguishing* if any two adjacent vertices are
incident with different sets of colors. Zhang, Liu, and Wang (2002) originally conjectured that
every connected graph on at least $6$ vertices (or more generally every graph whose components
each have at least $6$ vertices) has such a coloring with at most $\Delta + 2$ colors. The
formulation formalized below—for graphs with no isolated edge and maximum degree $\Delta \ge 3$—is
Conjecture 1 of Joret and Lochet (2020); the hypothesis $\Delta \ge 3$ excludes $C_5$, which needs
$5 = \Delta + 3$ colors.

Hatami proved that $\Delta + 300$ colors suffice when $\Delta$ is sufficiently large. Joret and
Lochet (Theorem 2) improved this bound to $\Delta + 19$, likewise for sufficiently large maximum
degree $\Delta$. The $\Delta + 2$ bound remains open.

MSC: 05C15.

*References:*
* Z. Zhang, L. Liu, and J. Wang, *Adjacent strong edge coloring of graphs*,
  [Appl. Math. Lett. **15** (2002), 623–626](https://doi.org/10.1016/S0893-9659(02)80015-5).
* H. Hatami, *$\Delta + 300$ is a bound on the adjacent vertex distinguishing edge chromatic
  number*, J. Combin. Theory Ser. B **95** (2005), 246–256.
* G. Joret and W. Lochet, *Progress on the adjacent vertex distinguishing edge colouring
  conjecture*, SIAM J. Discrete Math. **34** (2020), 2221–2238.
  [arXiv:1804.06104](https://arxiv.org/abs/1804.06104)
-/

@[expose] public section

open Finset SimpleGraph

namespace ZhangLiuWangAvdEdgeColoringConjecture

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The edge of `G` underlying an incident edge. -/
@[category API, AMS 5]
def incidentEdge (G : SimpleGraph V) [DecidableRel G.Adj] (v : V)
    (e : {e // e ∈ G.incidenceFinset v}) : G.edgeSet :=
  ⟨e.1, G.incidenceSet_subset v ((mem_incidenceFinset (G := G)).1 e.2)⟩

/-- The set of colors on the edges incident with `v`. -/
@[category API, AMS 5]
def colorSet (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : G.EdgeLabeling α) (v : V) : Finset α :=
  (G.incidenceFinset v).attach.image fun e => c (incidentEdge G v e)

/-- A proper edge coloring in which adjacent vertices see different color sets. -/
@[category API, AMS 5]
def IsAVDEdgeColoring (G : SimpleGraph V) [DecidableRel G.Adj] {α : Type*} [DecidableEq α]
    (c : G.EdgeLabeling α) : Prop :=
  G.IsProperEdgeColoring c ∧ ∀ u v, G.Adj u v → colorSet G c u ≠ colorSet G c v

/--
**The Zhang–Liu–Wang conjecture (2002).**

Every finite simple graph with no isolated edge and maximum degree $\Delta \ge 3$ has an
adjacent vertex distinguishing proper edge coloring with at most $\Delta + 2$ colors.
-/
@[category research open, AMS 5]
theorem zhang_liu_wang_avd_edge_coloring_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj],
      NoIsolatedEdge G → 3 ≤ G.maxDegree →
        ∃ c : G.EdgeLabeling (Fin (G.maxDegree + 2)), IsAVDEdgeColoring G c := by
  sorry

/-- Under a proper edge coloring, the color set of a vertex has size equal to its degree. -/
@[category API, AMS 5]
lemma card_colorSet_eq_degree {G : SimpleGraph V} [DecidableRel G.Adj] {α : Type*}
    [DecidableEq α] {c : G.EdgeLabeling α} (hc : G.IsProperEdgeColoring c) (v : V) :
    (colorSet G c v).card = G.degree v := by
  have hinj : Function.Injective fun e : {e // e ∈ G.incidenceFinset v} =>
      c (incidentEdge G v e) := by
    intro e f hef
    by_contra hne
    have hadj : EdgesAdjacent e.1 f.1 :=
      ⟨v, ((mem_incidenceFinset (G := G)).1 e.2).2,
        ((mem_incidenceFinset (G := G)).1 f.2).2⟩
    have hne' : incidentEdge G v e ≠ incidentEdge G v f := by
      intro h
      exact hne (Subtype.ext (congrArg (fun x : G.edgeSet => (x : Sym2 V)) h))
    exact hc _ _ hne' hadj hef
  rw [colorSet, card_image_of_injective _ hinj, card_attach, card_incidenceFinset_eq_degree]

/-- An AVD coloring with `k` colors needs at least `Δ(G)` colors. -/
@[category test, AMS 5]
theorem maxDegree_le_of_isAVDEdgeColoring {G : SimpleGraph V} [DecidableRel G.Adj] {k : ℕ}
    {c : G.EdgeLabeling (Fin k)} (hc : IsAVDEdgeColoring G c) :
    G.maxDegree ≤ k := by
  cases isEmpty_or_nonempty V with
  | inl hV =>
    have : G.maxDegree = 0 := maxDegree_of_subsingleton (G := G)
    omega
  | inr hV =>
    obtain ⟨v, hv⟩ := G.exists_maximal_degree_vertex
    have hcard : (colorSet G c v).card = G.degree v := card_colorSet_eq_degree hc.1 v
    have hle : (colorSet G c v).card ≤ k := by
      simpa using card_le_univ (colorSet G c v)
    omega

/-- If two adjacent vertices have degree `Δ(G)`, an AVD coloring needs at least `Δ(G) + 1` colors. -/
@[category test, AMS 5]
theorem maxDegree_succ_le_of_adjacent_maxDegree {G : SimpleGraph V} [DecidableRel G.Adj]
    {k : ℕ} {c : G.EdgeLabeling (Fin k)} (hc : IsAVDEdgeColoring G c) {u v : V}
    (huv : G.Adj u v) (hu : G.degree u = G.maxDegree) (hv : G.degree v = G.maxDegree) :
    G.maxDegree + 1 ≤ k := by
  have hk : G.maxDegree ≤ k := maxDegree_le_of_isAVDEdgeColoring hc
  by_contra hlt
  have hkΔ : k = G.maxDegree := by omega
  have hcu : (colorSet G c u).card = k := by
    rw [card_colorSet_eq_degree hc.1, hu, hkΔ]
  have hcv : (colorSet G c v).card = k := by
    rw [card_colorSet_eq_degree hc.1, hv, hkΔ]
  have hu' : colorSet G c u = univ := eq_univ_of_card _ (by simpa using hcu)
  have hv' : colorSet G c v = univ := eq_univ_of_card _ (by simpa using hcv)
  exact hc.2 u v huv (hu'.trans hv'.symm)

/-- The isolated edge `K₂` has no AVD edge coloring. -/
@[category test, AMS 5]
theorem not_isAVDEdgeColoring_completeGraph_two {k : ℕ}
    (c : (completeGraph (Fin 2)).EdgeLabeling (Fin k)) :
    ¬ IsAVDEdgeColoring (completeGraph (Fin 2)) c := by
  intro hc
  have hinc : ∀ v : Fin 2, (completeGraph (Fin 2)).incidenceFinset v = {s(0, 1)} := by
    intro v
    ext e
    rw [mem_incidenceFinset, mem_singleton]
    constructor
    · intro ⟨he, hv⟩
      induction e with
      | h a b =>
        rw [mem_edgeSet, completeGraph_eq_top, top_adj] at he
        fin_cases a <;> fin_cases b <;> first | exact absurd rfl he | rfl | exact Sym2.eq_swap
    · intro he
      subst he
      refine ⟨?_, ?_⟩
      · rw [mem_edgeSet, completeGraph_eq_top, top_adj]
        decide
      · fin_cases v <;> simp
  have hset : ∀ v : Fin 2,
      colorSet (completeGraph (Fin 2)) c v =
        {c ⟨s(0, 1), by simp [completeGraph_eq_top]⟩} := by
    intro v
    ext a
    simp only [colorSet, mem_image, mem_attach, true_and, mem_singleton]
    constructor
    · rintro ⟨e, he⟩
      have : e.1 = s(0, 1) := by
        have := e.2
        simpa [hinc] using this
      have he' : c ⟨s(0, 1), by simp [completeGraph_eq_top]⟩ = a := by
        convert he
        exact this.symm
      exact he'.symm
    · intro ha
      refine ⟨⟨s(0, 1), by simp [hinc]⟩, ?_⟩
      simpa [incidentEdge] using ha.symm
  exact hc.2 0 1 (by simp [completeGraph_eq_top]) (by simp [hset])

/-- An edgeless graph has an AVD coloring with zero colors. -/
@[category test, AMS 5]
theorem isAVDEdgeColoring_bot (V : Type*) [Fintype V] [DecidableEq V] :
    ∃ c : (⊥ : SimpleGraph V).EdgeLabeling (Fin 0),
      IsAVDEdgeColoring (⊥ : SimpleGraph V) c := by
  have hempty : IsEmpty (⊥ : SimpleGraph V).edgeSet := ⟨fun e => by
    have : (e : Sym2 V) ∈ (∅ : Set (Sym2 V)) := by
      simpa using e.2
    exact this.elim⟩
  refine ⟨fun e => (hempty.false e).elim, ?_, ?_⟩
  · intro e
    exact (hempty.false e).elim
  · intro u v huv
    simp at huv

/-- Every edge of `K₃` is one of the three pairs. -/
@[category API, AMS 5]
lemma completeGraph_three_edge (e : (completeGraph (Fin 3)).edgeSet) :
    e.1 = s(0, 1) ∨ e.1 = s(0, 2) ∨ e.1 = s(1, 2) := by
  rcases e with ⟨e, he⟩
  induction e with
  | h a b =>
    fin_cases a <;> fin_cases b
    · simp [completeGraph_eq_top] at he
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inl Sym2.eq_swap
    · simp [completeGraph_eq_top] at he
    · exact Or.inr (Or.inr rfl)
    · exact Or.inr (Or.inl Sym2.eq_swap)
    · exact Or.inr (Or.inr Sym2.eq_swap)
    · simp [completeGraph_eq_top] at he

/-- The rainbow coloring of `K₃`. -/
@[category API, AMS 5]
def triangleColoring : (completeGraph (Fin 3)).EdgeLabeling (Fin 3) := fun e =>
  if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else 2

@[category API, AMS 5]
lemma triangleColoring_apply (e : (completeGraph (Fin 3)).edgeSet) :
    triangleColoring e =
      if e.1 = s(0, 1) then 0 else if e.1 = s(0, 2) then 1 else 2 :=
  rfl

/-- The rainbow coloring of `K₃` is proper. -/
@[category API, AMS 5]
lemma triangleColoring_proper :
    (completeGraph (Fin 3)).IsProperEdgeColoring triangleColoring := by
  intro e f hef _
  rcases completeGraph_three_edge e with he | he | he <;>
    rcases completeGraph_three_edge f with hf | hf | hf
  · exact (hef (Subtype.ext (he.trans hf.symm))).elim
  · simp [triangleColoring_apply, he, hf]
  · simp [triangleColoring_apply, he, hf]
  · simp [triangleColoring_apply, he, hf]
  · exact (hef (Subtype.ext (he.trans hf.symm))).elim
  · simp [triangleColoring_apply, he, hf]
  · simp [triangleColoring_apply, he, hf]
  · simp [triangleColoring_apply, he, hf]
  · exact (hef (Subtype.ext (he.trans hf.symm))).elim

/-- The rainbow coloring of `K₃` is adjacent vertex distinguishing. -/
@[category test, AMS 5]
theorem isAVDEdgeColoring_completeGraph_three :
    IsAVDEdgeColoring (completeGraph (Fin 3)) triangleColoring := by
  refine ⟨triangleColoring_proper, ?_⟩
  have hc0 : colorSet (completeGraph (Fin 3)) triangleColoring 0 = {0, 1} := by decide
  have hc1 : colorSet (completeGraph (Fin 3)) triangleColoring 1 = {0, 2} := by decide
  have hc2 : colorSet (completeGraph (Fin 3)) triangleColoring 2 = {1, 2} := by decide
  intro u v huv
  fin_cases u <;> fin_cases v
  · simp [completeGraph_eq_top] at huv
  · simp [hc0, hc1]
    decide
  · simp [hc0, hc2]
    decide
  · simp [hc0, hc1]
    decide
  · simp [completeGraph_eq_top] at huv
  · simp [hc1, hc2]
    decide
  · simp [hc0, hc2]
    decide
  · simp [hc1, hc2]
    decide
  · simp [completeGraph_eq_top] at huv

/-- `K₃` satisfies the adjacent vertex distinguishing bound `Δ + 2`. -/
@[category test, AMS 5]
theorem completeGraph_three_avd_le_maxDegree_add_two :
    ∃ c : (completeGraph (Fin 3)).EdgeLabeling
        (Fin ((completeGraph (Fin 3)).maxDegree + 2)),
      IsAVDEdgeColoring (completeGraph (Fin 3)) c := by
  have hΔ : (completeGraph (Fin 3)).maxDegree = 2 := by
    have hle : (completeGraph (Fin 3)).maxDegree ≤ 2 :=
      maxDegree_le_of_forall_degree_le _ 2 fun v => by simp
    have hge : 2 ≤ (completeGraph (Fin 3)).maxDegree := by
      have hdeg : (completeGraph (Fin 3)).degree 0 = 2 := by simp
      have := degree_le_maxDegree (G := completeGraph (Fin 3)) (0 : Fin 3)
      omega
    omega
  have hle : 3 ≤ (completeGraph (Fin 3)).maxDegree + 2 := by omega
  let c : (completeGraph (Fin 3)).EdgeLabeling
      (Fin ((completeGraph (Fin 3)).maxDegree + 2)) :=
    fun e => Fin.castLE hle (triangleColoring e)
  refine ⟨c, ?_, ?_⟩
  · intro e f hef hadj
    exact (Fin.castLE_injective hle).ne (triangleColoring_proper e f hef hadj)
  · intro u v huv hsame
    apply isAVDEdgeColoring_completeGraph_three.2 u v huv
    have himage : ∀ w,
        colorSet (completeGraph (Fin 3)) c w =
          (colorSet (completeGraph (Fin 3)) triangleColoring w).image (Fin.castLE hle) := by
      intro w
      ext a
      simp [colorSet, c]
    exact image_injective (Fin.castLE_injective hle) (by simpa [himage] using hsame)

end ZhangLiuWangAvdEdgeColoringConjecture
