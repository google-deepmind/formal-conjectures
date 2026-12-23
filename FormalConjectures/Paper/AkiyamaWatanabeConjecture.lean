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
# The Akiyama–Watanabe conjecture

*References:*
* [AW87] J. Akiyama and M. Watanabe, *Maximum induced forests of planar graphs*,
  Graphs Combin. 3 (1987), 201–202.
* [AH98] M. O. Albertson and R. Haas, a problem raised at the DIMACS Graph Coloring Week,
  1998. Independently conjectured the same $5n/8$ bound.
* [WXY16] Y. Wang, Q. Xie and X. Yu, *Induced forests in bipartite planar graphs*,
  [arXiv:1605.00047](https://arxiv.org/abs/1605.00047).
* [Ju26] H. Jung, *A 15/31 counterexample family to the Albertson–Berman conjecture*,
  [arXiv:2608.17350](https://arxiv.org/abs/2608.17350), 13 December 2026.

Akiyama and Watanabe conjectured that every bipartite planar graph on $n$ vertices
has an induced forest on at least $5n/8$ vertices. The bound is tight for the
$3$-cube. Wang, Xie and Yu proved the weaker bound $\lceil(4n+3)/7\rceil$.
Jung records that the conjecture remains open.
-/

@[expose] public section

open SimpleGraph

namespace AkiyamaWatanabeConjecture

variable {V W : Type*}

/-- A **subdivision model** of `H` in `G`: an injective map of the vertices of `H`
to branch vertices of `G`, together with a path for each edge of `H` whose
internal vertices avoid the branch vertices and the internal vertices of every
other such path. -/
structure IsSubdivisionModel (H : SimpleGraph W) (G : SimpleGraph V) (f : W → V)
    (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')) : Prop where
  injective : Function.Injective f
  isPath : ∀ w w' h, (P w w' h).IsPath
  internal_avoid : ∀ w w' h x, x ∈ (P w w' h).support.tail.dropLast → x ∉ Set.range f
  internal_disjoint : ∀ w₁ w₁' h₁ w₂ w₂' h₂, s(w₁, w₁') ≠ s(w₂, w₂') →
    ∀ x, x ∈ (P w₁ w₁' h₁).support.tail.dropLast → x ∉ (P w₂ w₂' h₂).support.tail.dropLast

/-- `G` contains a **subdivision** of `H`. -/
def ContainsSubdivision (H : SimpleGraph W) (G : SimpleGraph V) : Prop :=
  ∃ (f : W → V) (P : ∀ w w', H.Adj w w' → G.Walk (f w) (f w')), IsSubdivisionModel H G f P

/-- A finite simple graph is **planar** when it contains neither a subdivision of
$K_5$ nor a subdivision of $K_{3,3}$. This is Kuratowski's theorem. -/
def IsPlanar (G : SimpleGraph V) : Prop :=
  ¬ ContainsSubdivision (⊤ : SimpleGraph (Fin 5)) G ∧
    ¬ ContainsSubdivision (completeBipartiteGraph (Fin 3) (Fin 3)) G

/-- `S` induces a **forest** in `G` when the induced subgraph `G[S]` is acyclic. -/
def IsInducedForest (G : SimpleGraph V) (S : Finset V) : Prop :=
  (G.induce (S : Set V)).IsAcyclic

/--
**The Akiyama–Watanabe conjecture (1987).**

Every finite bipartite planar graph on $n$ vertices has an induced forest on at
least $5n/8$ vertices.
-/
@[category research open, AMS 5]
theorem akiyama_watanabe_conjecture :
    ∀ {V : Type} [Fintype V] [DecidableEq V] (G : SimpleGraph V),
      G.IsBipartite → IsPlanar G →
        ∃ S : Finset V, IsInducedForest G S ∧ 5 * Fintype.card V ≤ 8 * S.card := by
  sorry

/-- The identity map with one-edge paths is a subdivision model of `G` in itself. -/
@[category API, AMS 5]
lemma containsSubdivision_self (G : SimpleGraph V) : ContainsSubdivision G G := by
  refine ⟨id, fun u v h => Walk.cons h Walk.nil, ⟨Function.injective_id, fun u v h => ?_,
    fun u v h x hx => ?_, fun u₁ v₁ h₁ u₂ v₂ h₂ _ x hx => ?_⟩⟩
  · exact Walk.IsPath.cons Walk.IsPath.nil (by simpa using G.ne_of_adj h)
  · simp at hx
  · simp at hx

/-- A graph on fewer vertices than `H` contains no subdivision of `H`. -/
@[category API, AMS 5]
lemma not_containsSubdivision_of_card_lt [Fintype V] [Fintype W]
    (H : SimpleGraph W) (G : SimpleGraph V) (hcard : Fintype.card V < Fintype.card W) :
    ¬ ContainsSubdivision H G := by
  rintro ⟨f, _, hf⟩
  exact (Nat.not_le_of_gt hcard) (Fintype.card_le_of_injective f hf.injective)

/-- A graph on at most four vertices is planar. -/
@[category API, AMS 5]
lemma isPlanar_of_card_le_four [Fintype V] (G : SimpleGraph V)
    (hcard : Fintype.card V ≤ 4) : IsPlanar G := by
  constructor
  · exact not_containsSubdivision_of_card_lt _ _ (Nat.lt_succ_of_le hcard)
  · refine not_containsSubdivision_of_card_lt _ _ ?_
    have hK : Fintype.card (Fin 3 ⊕ Fin 3) = 6 := by simp
    omega

/-- The path on three vertices is planar. -/
@[category API, AMS 5]
lemma isPlanar_pathGraph_three : IsPlanar (pathGraph 3) :=
  isPlanar_of_card_le_four _ (by simp)

/-- The $4$-cycle is bipartite. -/
@[category API, AMS 5]
lemma isBipartite_cycleGraph_four : (cycleGraph 4).IsBipartite :=
  IsBipartite.cycleGraph_of_even (by decide)

/-- The $4$-cycle is planar. -/
@[category API, AMS 5]
lemma isPlanar_cycleGraph_four : IsPlanar (cycleGraph 4) :=
  isPlanar_of_card_le_four _ (by simp)

/-- The whole vertex set of a path induces a forest. -/
@[category API, AMS 5]
lemma isInducedForest_pathGraph_univ (n : ℕ) :
    IsInducedForest (pathGraph n) Finset.univ := by
  change ((pathGraph n).induce ((Finset.univ : Finset (Fin n)) : Set (Fin n))).IsAcyclic
  rw [Finset.coe_univ]
  exact (induceUnivIso (pathGraph n)).isAcyclic_iff.2 (isAcyclic_pathGraph n)

/-- The three vertices `{0,1,2}` of the $4$-cycle. -/
def cycleGraphFourForest : Finset (Fin 4) := {0, 1, 2}

/-- The induced subgraph of the $4$-cycle on `{0,1,2}` embeds into the path on
three vertices. -/
def cycleGraphFourForestEmbedding :
    (cycleGraph 4).induce (cycleGraphFourForest : Set (Fin 4)) ↪g pathGraph 3 where
  toFun v :=
    ⟨v.1.1, by
      have hv : v.1 ∈ cycleGraphFourForest := v.2
      simp [cycleGraphFourForest] at hv
      rcases hv with h | h | h <;> simp [h]⟩
  inj' := by
    intro a b h
    apply Subtype.ext
    apply Fin.ext
    exact congrArg (fun x : Fin 3 => x.1) h
  map_rel_iff' := by
    intro a b
    have ha : a.1 = 0 ∨ a.1 = 1 ∨ a.1 = 2 := by
      simpa [cycleGraphFourForest] using a.2
    have hb : b.1 = 0 ∨ b.1 = 1 ∨ b.1 = 2 := by
      simpa [cycleGraphFourForest] using b.2
    rcases ha with ha | ha | ha <;> rcases hb with hb | hb | hb <;>
      simp [pathGraph_adj, cycleGraph_adj', ha, hb] <;> decide

/-- Three consecutive vertices of the $4$-cycle induce a forest. -/
@[category API, AMS 5]
lemma isInducedForest_cycleGraph_four :
    IsInducedForest (cycleGraph 4) cycleGraphFourForest :=
  (isAcyclic_pathGraph 3).embedding cycleGraphFourForestEmbedding

/-- $K_{3,3}$ is not planar. -/
@[category API, AMS 5]
lemma not_isPlanar_completeBipartiteGraph_three :
    ¬ IsPlanar (completeBipartiteGraph (Fin 3) (Fin 3)) := by
  intro h
  exact h.2 (containsSubdivision_self _)

/-- The $4$-cycle has an induced forest on three vertices, which meets the
$5n/8$ bound. -/
@[category API, AMS 5]
lemma cycleGraph_four_induced_forest_bound :
    ∃ S : Finset (Fin 4),
      IsInducedForest (cycleGraph 4) S ∧ 5 * Fintype.card (Fin 4) ≤ 8 * S.card := by
  refine ⟨cycleGraphFourForest, isInducedForest_cycleGraph_four, ?_⟩
  decide

end AkiyamaWatanabeConjecture
